/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.Auxiliary.MeasureTheory
public import BrownianMotion.Gaussian.Moment
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Quadratic variation of Brownian motion in `L²`

For a pre-Brownian motion `B` and a partition `0 = s₀ ≤ s₁ ≤ ⋯ ≤ sₙ`, the squared increments
`(B_{s_{k+1}} - B_{s_k})²` are independent with mean `s_{k+1} - s_k` and variance
`2 (s_{k+1} - s_k)²` (the fourth moment of a Gaussian is three times the squared variance). Hence
`∑ₖ (B_{s_{k+1}} - B_{s_k})²` has mean `sₙ` and variance `2 ∑ₖ (s_{k+1} - s_k)²`, at most `2 δ sₙ`
when the mesh is at most `δ`. Along partitions of `[0, t]` with mesh tending to `0`, the sums of
squared increments therefore converge to `t` in `L²` and in measure.

This is the pathwise `L²` statement, with no filtration. It is not the predictable quadratic
variation `predQuadVariation` of `BrownianMotion.StochasticIntegral.QuadraticVariation`, which is
defined through the Doob–Meyer decomposition.

## Main statements

* `IsPreBrownianReal.integral_sq_sum_increment_sq_sub`: the exact identity
  `∫ (∑ₖ (B_{s_{k+1}} - B_{s_k})² - sₙ)² = 2 ∑ₖ (s_{k+1} - s_k)²`
* `IsPreBrownianReal.integral_sq_sum_increment_sq_sub_le`: the bound `≤ 2 δ sₙ` for mesh at most `δ`
* `IsPreBrownianReal.tendsto_eLpNorm_sum_increment_sq_sub`: `L²` convergence to `t` along
  partitions of `[0, t]` with mesh tending to `0`
* `IsPreBrownianReal.tendstoInMeasure_sum_increment_sq`: convergence in measure to `t`
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-- For `f ∈ L²`, `‖f‖_{L²} = √(∫ f²)`. -/
lemma MemLp.eLpNorm_two_eq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, f x ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp [Real.sqrt_eq_rpow]

end MeasureTheory

namespace ProbabilityTheory

/-- The even moments of the centred Gaussian law: `∫ x ^ (2 n) dN(0, v) = vⁿ (2n - 1)‼`. -/
lemma integral_pow_two_mul_gaussianReal (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂gaussianReal 0 v = v ^ n * (2 * n - 1).doubleFactorial := by
  have h := centralMoment_two_mul_gaussianReal 0 v.sqrt n
  rw [NNReal.sq_sqrt, centralMoment_of_integral_id_eq_zero _ (by simp), pow_mul,
    ← NNReal.coe_pow, NNReal.sq_sqrt] at h
  exact_mod_cast h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The even moments of an increment of a pre-Brownian motion:
`E[(B_t - B_s) ^ (2 n)] = (t - s)ⁿ (2n - 1)‼`. -/
lemma IsPreBrownianReal.integral_increment_pow_two_mul (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) (n : ℕ) :
    ∫ ω, (B t ω - B s ω) ^ (2 * n) ∂P = ((t : ℝ) - s) ^ n * (2 * n - 1).doubleFactorial := by
  have h := (hB.hasLaw_sub t s).integral_comp (f := fun x : ℝ ↦ x ^ (2 * n)) (by fun_prop)
  rw [integral_pow_two_mul_gaussianReal, coe_nndist, Real.dist_eq] at h
  simpa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] using h

/-- A squared increment of a pre-Brownian motion is in `L²`. -/
lemma IsPreBrownianReal.memLp_two_sq_increment (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    MemLp (fun ω ↦ (B t ω - B s ω) ^ 2) 2 P := by
  have h4 : MemLp (B t - B s) (4 : ℕ) P :=
    (hB.hasLaw_sub t s).memLp (by exact_mod_cast memLp_id_gaussianReal' 4 (by simp))
  refine (memLp_two_iff_integrable_sq
    (((hB.aemeasurable t).sub (hB.aemeasurable s)).pow_const 2).aestronglyMeasurable).2 ?_
  refine (h4.integrable_norm_pow (by simp)).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← pow_mul]
  exact Even.pow_abs ⟨2, rfl⟩ _

/-- A centred sum of squared increments of a pre-Brownian motion is in `L²`. -/
lemma IsPreBrownianReal.memLp_two_sum_sq_increment_sub (hB : IsPreBrownianReal B P)
    (s : ℕ → ℝ≥0) (n : ℕ) (r : ℝ) :
    MemLp (fun ω ↦ ∑ k ∈ range n, (B (s (k + 1)) ω - B (s k) ω) ^ 2 - r) 2 P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (memLp_finsetSum _ fun k _ ↦ hB.memLp_two_sq_increment _ _).sub (memLp_const r)

/-- **Quadratic variation of Brownian motion in `L²`.** For a monotone partition `s` of `[0, sₙ]`
starting at `0`, the mean-square distance of `∑ₖ (B_{s_{k+1}} - B_{s_k})²` from `sₙ` is
`2 ∑ₖ (s_{k+1} - s_k)²`. -/
theorem IsPreBrownianReal.integral_sq_sum_increment_sq_sub (hB : IsPreBrownianReal B P)
    {s : ℕ → ℝ≥0} (hs : Monotone s) (hs0 : s 0 = 0) (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, (B (s (k + 1)) ω - B (s k) ω) ^ 2 - s n) ^ 2 ∂P
      = ∑ k ∈ range n, 2 * ((s (k + 1) : ℝ) - s k) ^ 2 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  set Z : ℕ → Ω → ℝ := fun k ω ↦ (B (s (k + 1)) ω - B (s k) ω) ^ 2 with hZ
  have hmean (k : ℕ) : ∫ ω, Z k ω ∂P = (s (k + 1) : ℝ) - s k := by
    simpa using hB.integral_increment_pow_two_mul (hs k.le_succ) 1
  have hvar (k : ℕ) : variance (Z k) P = 2 * ((s (k + 1) : ℝ) - s k) ^ 2 := by
    have h : ∫ ω, Z k ω ^ 2 ∂P = 3 * ((s (k + 1) : ℝ) - s k) ^ 2 := by
      simpa [hZ, ← pow_mul, Nat.doubleFactorial, mul_comm] using
        hB.integral_increment_pow_two_mul (hs k.le_succ) 2
    rw [variance_eq_sub (hB.memLp_two_sq_increment _ _)]
    simp only [Pi.pow_apply]
    rw [h, hmean]
    ring
  have hind : iIndepFun Z P :=
    (hB.hasIndepIncrements.nat hs).comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop
  have hint (k : ℕ) : Integrable (Z k) P := (hB.memLp_two_sq_increment _ _).integrable one_le_two
  have hsum : ∫ ω, ∑ k ∈ range n, Z k ω ∂P = s n := by
    rw [integral_finsetSum _ fun k _ ↦ hint k]
    simpa [hmean, hs0] using Finset.sum_range_sub (fun k ↦ (s k : ℝ)) n
  have hmem : MemLp (fun ω ↦ ∑ k ∈ range n, Z k ω) 2 P :=
    memLp_finsetSum _ fun k _ ↦ hB.memLp_two_sq_increment _ _
  calc _ = variance (fun ω ↦ ∑ k ∈ range n, Z k ω) P := by
        rw [variance_eq_integral hmem.aemeasurable, hsum]
    _ = variance (∑ k ∈ range n, Z k) P := by rw [Finset.sum_fn]
    _ = ∑ k ∈ range n, variance (Z k) P :=
        IndepFun.variance_sum (fun k _ ↦ hB.memLp_two_sq_increment _ _)
          fun i _ j _ hij ↦ hind.indepFun hij
    _ = _ := sum_congr rfl fun k _ ↦ hvar k

/-- If every gap of the partition is at most `δ`, the mean-square distance of
`∑ₖ (B_{s_{k+1}} - B_{s_k})²` from `sₙ` is at most `2 δ sₙ`. -/
theorem IsPreBrownianReal.integral_sq_sum_increment_sq_sub_le (hB : IsPreBrownianReal B P)
    {s : ℕ → ℝ≥0} (hs : Monotone s) (hs0 : s 0 = 0) {n : ℕ} {δ : ℝ}
    (hδ : ∀ k < n, (s (k + 1) : ℝ) - s k ≤ δ) :
    ∫ ω, (∑ k ∈ range n, (B (s (k + 1)) ω - B (s k) ω) ^ 2 - s n) ^ 2 ∂P ≤ 2 * δ * s n := by
  rw [hB.integral_sq_sum_increment_sq_sub hs hs0]
  calc ∑ k ∈ range n, 2 * ((s (k + 1) : ℝ) - s k) ^ 2
      ≤ ∑ k ∈ range n, 2 * δ * ((s (k + 1) : ℝ) - s k) := by
        refine sum_le_sum fun k hk ↦ ?_
        have := hδ k (mem_range.1 hk)
        have : (0 : ℝ) ≤ s (k + 1) - s k := sub_nonneg.2 (NNReal.coe_le_coe.2 (hs k.le_succ))
        nlinarith
    _ = 2 * δ * s n := by
        rw [← mul_sum]
        simpa [hs0] using congrArg (2 * δ * ·) (Finset.sum_range_sub (fun k ↦ (s k : ℝ)) n)

/-- **Quadratic variation of Brownian motion in `L²`, along refining partitions.** Let `s i` be a
monotone partition of `[0, t]` into `m i` pieces, starting at `0`, with every gap at most `δ i`,
where `δ i → 0`. Then the sums of squared increments of a pre-Brownian motion converge to `t` in
`L²`. -/
theorem IsPreBrownianReal.tendsto_eLpNorm_sum_increment_sq_sub (hB : IsPreBrownianReal B P)
    {ι : Type*} {l : Filter ι} {t : ℝ≥0} {m : ι → ℕ} {s : ι → ℕ → ℝ≥0} {δ : ι → ℝ}
    (hs : ∀ i, Monotone (s i)) (hs0 : ∀ i, s i 0 = 0) (hst : ∀ i, s i (m i) = t)
    (hδ : Tendsto δ l (𝓝 0)) (hmesh : ∀ i, ∀ k < m i, (s i (k + 1) : ℝ) - s i k ≤ δ i) :
    Tendsto (fun i ↦ eLpNorm
      (fun ω ↦ ∑ k ∈ range (m i), (B (s i (k + 1)) ω - B (s i k) ω) ^ 2 - t) 2 P) l (𝓝 0) := by
  have h0 : Tendsto (fun i ↦ ENNReal.ofReal √(2 * δ i * t)) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (Real.continuous_sqrt.tendsto _).comp ((hδ.const_mul 2).mul_const (t : ℝ))
    rwa [mul_zero, zero_mul, Real.sqrt_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) fun i ↦ ?_
  rw [(hB.memLp_two_sum_sq_increment_sub (s i) (m i) t).eLpNorm_two_eq]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simpa only [hst i] using
    hB.integral_sq_sum_increment_sq_sub_le (hs i) (hs0 i) (hmesh i)

/-- **Quadratic variation of Brownian motion in measure.** Under the hypotheses of
`IsPreBrownianReal.tendsto_eLpNorm_sum_increment_sq_sub`, the sums of squared increments converge
to `t` in measure. -/
theorem IsPreBrownianReal.tendstoInMeasure_sum_increment_sq (hB : IsPreBrownianReal B P)
    {ι : Type*} {l : Filter ι} {t : ℝ≥0} {m : ι → ℕ} {s : ι → ℕ → ℝ≥0} {δ : ι → ℝ}
    (hs : ∀ i, Monotone (s i)) (hs0 : ∀ i, s i 0 = 0) (hst : ∀ i, s i (m i) = t)
    (hδ : Tendsto δ l (𝓝 0)) (hmesh : ∀ i, ∀ k < m i, (s i (k + 1) : ℝ) - s i k ≤ δ i) :
    TendstoInMeasure P
      (fun i ω ↦ ∑ k ∈ range (m i), (B (s i (k + 1)) ω - B (s i k) ω) ^ 2) l fun _ ↦ (t : ℝ) :=
  tendstoInMeasure_of_tendsto_eLpNorm (by simp)
    (hB.tendsto_eLpNorm_sum_increment_sq_sub hs hs0 hst hδ hmesh)

end ProbabilityTheory
