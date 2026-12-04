/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brownian paths are nowhere differentiable

Almost surely, the path `t ↦ B_t` of a Brownian motion has no right derivative at any `x ≥ 0`,
hence is differentiable nowhere. The proof is the Paley–Wiener–Zygmund argument. It uses only the
independent Gaussian increments of a pre-Brownian motion, not the continuity of its paths.

If the path has a right derivative at some `x ≤ N`, then for all large `n` three consecutive
increments over the grid `ℕ / n`, starting at the first grid point after `x`, are at most `M / n`
in absolute value (`exists_three_small_increments`). Each increment is centred Gaussian of
variance `1 / n`, so by the small-ball bound `gaussianReal_abs_le_le` it is that small with
probability at most `M / √n`, and the three are independent. The union over the `nN + 1` possible
starting points has probability at most `(N + 1) M² (M / √n)`, which tends to `0`. The bad set is
contained in a countable union, over `N`, `M` and `n₀`, of the null sets `⋂ n ≥ n₀, E N M n`.

## Main statements

* `gaussianReal_abs_le_le`: `N(0, v)(|x| ≤ r) ≤ 2r / √(2πv)`
* `exists_three_small_increments`: a right derivative at `x ∈ [0, N]` forces three consecutive
  grid increments of size at most `M / n` for all large `n`
* `IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici`: almost surely no path has a right derivative
  at any `x ≥ 0`
* `IsPreBrownianReal.ae_not_differentiableAt`: almost surely no path is differentiable at any
  `x ≥ 0`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Real

namespace ProbabilityTheory

/-- **Small-ball bound.** The centred Gaussian law of variance `v ≠ 0` gives the window
`{x | |x| ≤ r}` mass at most `2r / √(2πv)`: the density never exceeds its value at the origin. -/
lemma gaussianReal_abs_le_le {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v {x | |x| ≤ r} ≤ ENNReal.ofReal (2 * r / √(2 * π * v)) := by
  have : {x : ℝ | |x| ≤ r} = Set.Icc (-r) r := by ext; simp [abs_le]
  rw [this, gaussianReal_apply _ hv]
  calc ∫⁻ x in Set.Icc (-r) r, gaussianPDF 0 v x
      ≤ ∫⁻ _ in Set.Icc (-r) r, ENNReal.ofReal (√(2 * π * v))⁻¹ := by
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal_def]
        exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _))
          (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
    _ = ENNReal.ofReal (2 * r / √(2 * π * v)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The window `{x | |x| ≤ c / n}` has mass at most `c / √n` under `N(0, 1 / n)`. -/
lemma gaussianReal_abs_le_le_inv {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    gaussianReal 0 (n : ℝ≥0)⁻¹ {x | |x| ≤ c / n} ≤ ENNReal.ofReal (c / √n) := by
  refine (gaussianReal_abs_le_le (by simpa) _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn0 : (0 : ℝ) < n := by positivity
  have h : 2 / √(n : ℝ) ≤ √(2 * π * ((n : ℝ≥0)⁻¹ : ℝ≥0)) := by
    rw [show (2 : ℝ) / √n = √(2 ^ 2 * (n : ℝ)⁻¹) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_inv]; ring]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    nlinarith [Real.pi_gt_three, inv_pos.2 hn0]
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
  calc 2 * (c / n) = c / √n * (2 / √n) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hn0.le]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Three small consecutive increments.** If `g` has a right derivative at `x ∈ [0, N]`, there
are `M` and `n₀` such that for every `n ≥ n₀` some grid index `k ≤ n N` has the three consecutive
increments of `g` over `[k / n, (k + 3) / n]` bounded by `M / n`. -/
lemma exists_three_small_increments {g : ℝ → ℝ} {x d : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hxN : x ≤ N) (hd : HasDerivWithinAt g d (Set.Ici x) x) :
    ∃ M n₀ : ℕ, ∀ n ≥ n₀, ∃ k ≤ n * N, ∀ m ∈ Finset.Ico k (k + 3),
      |g ((m + 1 : ℕ) / n) - g (m / n)| ≤ M / n := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 hd).def zero_lt_one)
  have key (y : ℝ) (hy : y ∈ Set.Ico x (x + η)) : |g y - g x| ≤ (|d| + 1) * (y - x) := by
    have hball : y ∈ Metric.ball x η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
      linarith [hy.2]
    have h : ‖g y - g x - (y - x) • d‖ ≤ 1 * ‖y - x‖ := hsub ⟨hball, hy.1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sub_nonneg.2 hy.1)] at h
    calc |g y - g x|
        = |(g y - g x - (y - x) * d) + (y - x) * d| := by ring_nf
      _ ≤ |g y - g x - (y - x) * d| + |(y - x) * d| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hy.1)]
        linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (8 * (|d| + 1))
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 / η)
  refine ⟨M, n₀, fun n hn ↦ ⟨⌈n * x⌉₊, ?_, fun m hm ↦ ?_⟩⟩
  · exact Nat.ceil_le.2 (by push_cast; gcongr)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) ((hn₀.le.trans (Nat.cast_le.2 hn)))
  have h4 : 4 / (n : ℝ) < η := by
    rw [div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hη).1 (hn₀.trans_le (Nat.cast_le.2 hn))
    linarith
  have hk := Nat.le_ceil (n * x)
  have hk' := Nat.ceil_lt_add_one (a := n * x) (by positivity)
  -- every grid point `m / n` with `⌈n x⌉ ≤ m ≤ ⌈n x⌉ + 3` is within `4 / n` after `x`
  have hb (m : ℕ) (h1 : ⌈n * x⌉₊ ≤ m) (h2 : m ≤ ⌈n * x⌉₊ + 3) :
      |g (m / n) - g x| ≤ (|d| + 1) * (4 / n) := by
    have h1' : (⌈n * x⌉₊ : ℝ) ≤ m := Nat.cast_le.2 h1
    have h2' : (m : ℝ) ≤ ⌈n * x⌉₊ + 3 := mod_cast h2
    have : (m : ℝ) / n ≤ x + 4 / n := by
      rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      linarith
    exact (key _ ⟨(le_div_iff₀ hn0).2 (by linarith), by linarith⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [Finset.mem_Ico] at hm
  calc |g ((m + 1 : ℕ) / n) - g (m / n)|
      ≤ |g ((m + 1 : ℕ) / n) - g x| + |g x - g (m / n)| := abs_sub_le _ _ _
    _ ≤ (|d| + 1) * (4 / n) + (|d| + 1) * (4 / n) :=
        add_le_add (hb _ (by omega) (by omega))
          (abs_sub_comm (g (m / n)) (g x) ▸ hb _ hm.1 (by omega))
    _ = 8 * (|d| + 1) / n := by ring
    _ ≤ M / n := by gcongr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- Each increment of a pre-Brownian motion over the grid `ℕ / n` has law `N(0, 1 / n)`. -/
lemma IsPreBrownianReal.hasLaw_grid_increment (hX : IsPreBrownianReal X P) (n i : ℕ) :
    HasLaw (fun ω ↦ X ((i + 1 : ℕ) / n) ω - X (i / n) ω) (gaussianReal 0 (n : ℝ≥0)⁻¹) P := by
  convert hX.hasLaw_sub ((i + 1 : ℕ) / n) (i / n) using 3
  rw [nndist_comm]
  ext
  simp [add_div]

/-- Three consecutive increments of a pre-Brownian motion over the grid `ℕ / n` are all at most
`c / n` in absolute value with probability at most `(c / √n)³`, by independence. -/
lemma IsPreBrownianReal.measure_three_increments_le (hX : IsPreBrownianReal X P) {n : ℕ}
    (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    P (⋂ m ∈ Finset.Ico k (k + 3), {ω | |X ((m + 1 : ℕ) / n) ω - X (m / n) ω| ≤ c / n})
      ≤ ENNReal.ofReal (c / √n) ^ 3 := by
  have hmono : Monotone (fun i : ℕ ↦ (i : ℝ≥0) / n) := fun a b hab ↦ by simp only; gcongr
  refine ((hX.hasIndepIncrements.nat hmono).measure_inter_preimage_eq_mul (Finset.Ico k (k + 3))
    (sets := fun _ ↦ {x : ℝ | |x| ≤ c / n}) fun _ _ ↦ by measurability).le.trans ?_
  calc ∏ i ∈ Finset.Ico k (k + 3), P ((fun ω ↦ X ((i + 1 : ℕ) / n) ω - X (i / n) ω) ⁻¹'
        {x : ℝ | |x| ≤ c / n})
      ≤ ∏ i ∈ Finset.Ico k (k + 3), ENNReal.ofReal (c / √n) :=
        by gcongr with i
           exact ((hX.hasLaw_grid_increment n i).measure_eq (by measurability)).trans_le
            (gaussianReal_abs_le_le_inv hn hc)
    _ = _ := by simp

/-- The probability that some grid index `k ≤ n N` has three consecutive increments of size at
most `c / n` is at most `(N + 1) c² (c / √n)`. -/
lemma IsPreBrownianReal.measure_exists_three_small_le (hX : IsPreBrownianReal X P) {n : ℕ}
    (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    P (⋃ k ∈ Finset.range (N * n + 1), ⋂ m ∈ Finset.Ico k (k + 3),
        {ω | |X ((m + 1 : ℕ) / n) ω - X (m / n) ω| ≤ c / n})
      ≤ ENNReal.ofReal ((N + 1) * c ^ 2 * (c / √n)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hreal : ((N * n + 1 : ℕ) : ℝ) * (c / √n) ^ 3 ≤ (N + 1) * c ^ 2 * (c / √n) := by
    have : ((N * n + 1 : ℕ) : ℝ) * (c ^ 2 / n) ≤ (N + 1) * c ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn0]
      push_cast
      nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
        : (1 : ℝ) ≤ n))]
    calc ((N * n + 1 : ℕ) : ℝ) * (c / √n) ^ 3
        = (((N * n + 1 : ℕ) : ℝ) * (c ^ 2 / n)) * (c / √n) := by
          rw [pow_succ, div_pow, Real.sq_sqrt hn0.le]
          ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ k ∈ Finset.range (N * n + 1), ENNReal.ofReal (c / √n) ^ 3 :=
        (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
          hX.measure_three_increments_le hn hc k
    _ = ENNReal.ofReal (((N * n + 1 : ℕ) : ℝ) * (c / √n) ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Brownian paths have no right derivative.** Almost surely, for every `x : ℝ≥0` and `d : ℝ`,
the path `t ↦ X t ω`, extended to `ℝ` by `X 0 ω` on the negative half-line, has no derivative
`d` within `[x, ∞)` at `x`. -/
theorem IsPreBrownianReal.ae_not_hasDerivWithinAt_Ici (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ≥0) (d : ℝ),
      ¬ HasDerivWithinAt (fun t : ℝ ↦ X t.toNNReal ω) d (Set.Ici (x : ℝ)) x := by
  -- the bad set lies in a countable union of null sets `⋂ n ≥ n₀, E N M n`
  let E (N M n : ℕ) : Set Ω := ⋃ k ∈ Finset.range (N * n + 1), ⋂ m ∈ Finset.Ico k (k + 3),
    {ω | |X ((m + 1 : ℕ) / n) ω - X (m / n) ω| ≤ M / n}
  have hnull (N M n₀ : ℕ) : P (⋂ n ≥ n₀, E N M n) = 0 := by
    have h : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((N + 1) * (M : ℝ) ^ 2 * (M / √n))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul (((N : ℝ) + 1) * (M : ℝ) ^ 2)
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto h
      (eventually_atTop.2 ⟨max n₀ 1, fun n hn ↦ ?_⟩))
    exact (measure_mono (Set.iInter₂_subset n ((le_max_left _ _).trans hn))).trans
      (hX.measure_exists_three_small_le (Nat.pos_iff_ne_zero.1
        ((le_max_right _ _).trans hn)) (Nat.cast_nonneg M) N)
  have toNNReal_natCast_div (m n : ℕ) : ((m : ℝ) / n).toNNReal = m / n := by
    ext
    simp only [Real.coe_toNNReal', NNReal.coe_div, NNReal.coe_natCast, sup_eq_left]
    positivity
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ N, ⋃ M, ⋃ n₀, ⋂ n ≥ n₀, E N M n) ?_ (by simp [hnull])
  intro ω hω
  obtain ⟨x, d, hd⟩ : ∃ (x : ℝ≥0) (d : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ X t.toNNReal ω) d (Set.Ici (x : ℝ)) x := by simpa using hω
  obtain ⟨N, hN⟩ := exists_nat_ge (x : ℝ)
  obtain ⟨M, n₀, h⟩ := exists_three_small_increments x.2 hN hd
  simp only [Set.mem_iUnion, Set.mem_iInter]
  refine ⟨N, M, n₀, fun n hn ↦ ?_⟩
  obtain ⟨k, hk, hm⟩ := h n hn
  simp only [E, Set.mem_iUnion, Set.mem_iInter, Finset.mem_range]
  refine ⟨k, by rw [mul_comm]; exact Nat.lt_succ_of_le hk, fun m hmk ↦ ?_⟩
  change |X ((m + 1 : ℕ) / n) ω - X (m / n) ω| ≤ M / n
  simpa only [toNNReal_natCast_div] using hm m hmk

/-- **Brownian paths are nowhere differentiable.** Almost surely, the path of a pre-Brownian
motion, extended to `ℝ` by `X 0 ω` on the negative half-line, is differentiable at no `x ≥ 0`. -/
theorem IsPreBrownianReal.ae_not_differentiableAt (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ x : ℝ≥0, ¬ DifferentiableAt ℝ (fun t : ℝ ↦ X t.toNNReal ω) x := by
  filter_upwards [hX.ae_not_hasDerivWithinAt_Ici] with ω hω x hx
  exact hω x _ hx.hasDerivAt.hasDerivWithinAt

end ProbabilityTheory
