/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The Wiener integral

For a pre-Brownian motion `B`, the Wiener integral is the linear isometry
`L²((0, ∞)) →ₗᵢ L²(P)` that sends the step function `𝟙_(s, t]` to the increment `B t - B s`.
It is the integral `f ↦ ∫ f dB` of deterministic square-integrable integrands.

The time axis is `ℝ`, carrying the Lebesgue measure restricted to `(0, ∞)`, since Mathlib puts no
measure on `ℝ≥0`. An integrand on `(0, T]` is its extension by zero.

## Main definitions

* `ProbabilityTheory.stepIndicator`: the step function `𝟙_(s, t]` in `L²((0, ∞))`.
* `ProbabilityTheory.IsPreBrownianReal.wienerIntegral`: the Wiener integral.

## Main statements

* `ProbabilityTheory.exists_unique_linearIsometry_apply_eq_of_inner_eq`: a family with the same
  Gram matrix as a total family in a Hilbert space extends to a unique linear isometry.
* `ProbabilityTheory.topologicalClosure_span_stepIndicator`: step functions are dense in `L²`.
* `ProbabilityTheory.IsPreBrownianReal.wienerIntegral_stepIndicator`: the integral of `𝟙_(s, t]`
  is the increment `B t - B s`.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_wienerIntegral`: the Wiener integral of `f` is
  centred Gaussian with variance `‖f‖²`.
* `ProbabilityTheory.hasLaw_gaussianReal_of_tendsto`: an `L²` limit of centred Gaussian random
  variables is a centred Gaussian.
-/

@[expose] public section

open MeasureTheory Filter Set Finsupp
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section Isometry

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma denseRange_linearCombination {x : ι → E}
    (hx : (Submodule.span ℝ (range x)).topologicalClosure = ⊤) :
    DenseRange (linearCombination ℝ x) := by
  rw [DenseRange, ← LinearMap.coe_range, range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 hx

/-- A family `y` with the same Gram matrix as a family `x` whose span is dense is the image of
`x` under a unique linear isometry. -/
theorem exists_unique_linearIsometry_apply_eq_of_inner_eq {x : ι → E} {y : ι → F}
    (hxy : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ)
    (hx : (Submodule.span ℝ (range x)).topologicalClosure = ⊤) :
    ∃! L : E →ₗᵢ[ℝ] F, ∀ i, L (x i) = y i := by
  have hnorm (v : ι →₀ ℝ) : ‖linearCombination ℝ y v‖ = ‖linearCombination ℝ x v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum, real_inner_smul_left,
      real_inner_smul_right, hxy]
  refine ⟨(linearCombination ℝ y).extendOfIsometry (denseRange_linearCombination hx) hnorm,
    fun i ↦ ?_, fun L hL' ↦ ?_⟩
  · simpa using LinearMap.extendOfIsometry_eq _ (denseRange_linearCombination hx) hnorm
      (single i 1)
  · exact (LinearMap.extendOfIsometry_unique _ _ _ L
    (lhom_ext fun i c ↦ by simp [hL' i])).symm

end Isometry

section StepFunction

local notation "ν₀" => (volume.restrict (Ioi (0 : ℝ)) : Measure ℝ)

lemma restrict_Ioi_zero_Ioc {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    ν₀ (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)), Real.volume_Ioc]

lemma restrict_Ioi_zero_Ioc_ne_top (s t : ℝ≥0) : ν₀ (Ioc (s : ℝ) t) ≠ ∞ := by
  rw [restrict_Ioi_zero_Ioc _ s.coe_nonneg]
  exact ENNReal.ofReal_ne_top

/-- The step function `𝟙_(s, t]` in `L²((0, ∞))`. -/
noncomputable def stepIndicator (s t : ℝ≥0) : Lp ℝ 2 ν₀ :=
  indicatorConstLp 2 measurableSet_Ioc (restrict_Ioi_zero_Ioc_ne_top s t) (1 : ℝ)

lemma inner_stepIndicator (s t u v : ℝ≥0) :
    ⟪stepIndicator s t, stepIndicator u v⟫_ℝ = max (min (t : ℝ) v - max (s : ℝ) u) 0 := by
  rw [stepIndicator, stepIndicator,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      (restrict_Ioi_zero_Ioc_ne_top s t) (restrict_Ioi_zero_Ioc_ne_top u v),
    Ioc_inter_Ioc, Measure.real, restrict_Ioi_zero_Ioc _ (le_max_of_le_left s.coe_nonneg),
    ENNReal.toReal_ofReal']

/-- Step functions `𝟙_(s, t]` with `s ≤ t` span a dense subspace of `L²((0, ∞))`. -/
theorem topologicalClosure_span_stepIndicator :
    (Submodule.span ℝ (range fun p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2} ↦
      stepIndicator p.1.1 p.1.2)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have h (s t : ℝ≥0) (hst : s ≤ t) : ∫ x in Ioc (s : ℝ) t, g x ∂ν₀ = 0 := by
    rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) measurableSet_Ioc
      (restrict_Ioi_zero_Ioc_ne_top s t) g]
    exact (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨⟨(s, t), hst⟩, rfl⟩)
  have hI (N : ℕ) : IsFiniteMeasure (Measure.restrict ν₀ (Ioc 0 N)) :=
    ⟨by rw [Measure.restrict_apply_univ, restrict_Ioi_zero_Ioc _ le_rfl]
        exact ENNReal.ofReal_lt_top⟩
  have key (N : ℕ) (S : Set ℝ) (hS : MeasurableSet S) : ∫ x in S ∩ Ioc 0 N, g x ∂ν₀ = 0 := by
    have := hI N
    have hgI : IntegrableOn g (Ioc 0 (N : ℝ)) ν₀ := ((Lp.memLp g).restrict _).integrable one_le_two
    refine MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Ioc_le ℝ) ?_ ?_ ?_ ?_ ?_
      S hS
    · rintro _ ⟨a₁, b₁, -, rfl⟩ _ ⟨a₂, b₂, -, rfl⟩ huv
      rw [Ioc_inter_Ioc] at huv
      exact ⟨a₁ ⊔ a₂, b₁ ⊓ b₂, (nonempty_Ioc.1 huv).le, (Ioc_inter_Ioc ..).symm⟩
    · simp
    · rintro _ ⟨a, b, -, rfl⟩
      rw [Ioc_inter_Ioc]
      by_cases hab : a ⊔ 0 ≤ b ⊓ N
      · have h0 : 0 ≤ b ⊓ (N : ℝ) := (le_max_right a 0).trans hab
        have := h a.toNNReal (b ⊓ N).toNNReal (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal _ h0]; exact hab)
        rwa [Real.coe_toNNReal', Real.coe_toNNReal _ h0] at this
      · rw [Ioc_eq_empty (not_lt.2 (not_le.1 hab).le), setIntegral_empty]
    · intro T hT hzero
      have hN := h 0 N zero_le
      simp only [NNReal.coe_zero, NNReal.coe_natCast] at hN
      rw [show Tᶜ ∩ Ioc 0 (N : ℝ) = Ioc 0 (N : ℝ) \ T by rw [inter_comm, sdiff_eq]]
      have := integral_inter_add_sdiff hT hgI
      rw [inter_comm] at this
      linarith
    · intro f hf hmeas hzero
      rw [iUnion_inter, integral_iUnion (fun n ↦ (hmeas n).inter measurableSet_Ioc) _ _]
      · simp [hzero]
      · exact hf.mono fun i j hij ↦ hij.mono inter_subset_left inter_subset_left
      · exact hgI.mono_set (iUnion_subset fun n ↦ inter_subset_right)
  have hae (N : ℕ) : g =ᵐ[Measure.restrict ν₀ (Ioc 0 N)] 0 := by
    have := hI N
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ ?_) fun s hs _ ↦ ?_
    · exact (((Lp.memLp g).restrict _).integrable one_le_two).integrableOn
    · rw [Measure.restrict_restrict hs]
      exact key N s hs
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hU : Measure.restrict ν₀ (⋃ N : ℕ, Ioc 0 (N : ℝ)) = ν₀ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge x
    exact mem_iUnion.2 ⟨N, hx, hN⟩
  have := (ae_restrict_iUnion_iff _ _).2 hae
  rwa [hU] at this

end StepFunction

section Gaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An `L²` limit of centred Gaussian random variables is a centred Gaussian, whose variance is the
squared `L²` norm. -/
theorem hasLaw_gaussianReal_of_tendsto [IsProbabilityMeasure P] {X : ℕ → Lp ℝ 2 P} {Z : Lp ℝ 2 P}
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (‖X n‖₊ ^ 2)) P) (hZ : Tendsto X atTop (𝓝 Z)) :
    HasLaw Z (gaussianReal 0 (‖Z‖₊ ^ 2)) P where
  aemeasurable := (Lp.aestronglyMeasurable Z).aemeasurable
  map_eq := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h₁ := (tendstoInMeasure_of_tendsto_Lp hZ).tendstoInDistribution
      (fun n ↦ (Lp.aestronglyMeasurable (X n)).aemeasurable) |>.tendsto_charFun t
    have h₂ : Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
        (𝓝 (charFun (gaussianReal 0 (‖Z‖₊ ^ 2)) t)) := by
      simp_rw [(hX _).map_eq, charFun_gaussianReal]
      refine Tendsto.comp (g := fun z : Lp ℝ 2 P ↦
        Complex.exp (t * (0 : ℝ) * Complex.I - ((‖z‖₊ ^ 2 : ℝ≥0) : ℂ) * t ^ 2 / 2)) ?_ hZ
      exact (by fun_prop : Continuous fun z : Lp ℝ 2 P ↦
        Complex.exp (t * (0 : ℝ) * Complex.I - ((‖z‖₊ ^ 2 : ℝ≥0) : ℂ) * t ^ 2 / 2)).tendsto Z
    exact tendsto_nhds_unique h₁ h₂

/-- A square-integrable Gaussian random variable with mean zero has law `N(0, ‖X‖²)`. -/
lemma hasLaw_gaussianReal_nnnorm_sq_of_hasGaussianLaw {X : Lp ℝ 2 P}
    (hX : HasGaussianLaw X P) (h₀ : P[X] = 0) : HasLaw X (gaussianReal 0 (‖X‖₊ ^ 2)) P where
  aemeasurable := hX.aemeasurable
  map_eq := by
    have hvar : Var[X; P] = ‖X‖ ^ 2 := by
      rw [variance_of_integral_eq_zero hX.aemeasurable h₀, ← real_inner_self_eq_norm_sq,
        L2.inner_def]
      simp [sq]
    rw [hX.map_eq_gaussianReal, h₀, hvar]
    congr
    ext
    simp

end Gaussian

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

lemma IsPreBrownianReal.memLp_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    MemLp (B t - B s) 2 P :=
  hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two

lemma IsPreBrownianReal.integral_sub_eval (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    P[B t - B s] = 0 := by
  exact (integral_sub (hB.integrable_eval t) (hB.integrable_eval s)).trans
    (by rw [hB.integral_eval, hB.integral_eval, sub_zero])

lemma IsPreBrownianReal.inner_toLp_sub (hB : IsPreBrownianReal B P) (s t u v : ℝ≥0) :
    ⟪(hB.memLp_sub s t).toLp _, (hB.memLp_sub u v).toLp _⟫_ℝ =
      min (t : ℝ) v - min (t : ℝ) u - min (s : ℝ) v + min (s : ℝ) u := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [L2.inner_def]
  calc ∫ ω, ⟪(hB.memLp_sub s t).toLp _ ω, (hB.memLp_sub u v).toLp _ ω⟫_ℝ ∂P
    _ = ∫ ω, (B t - B s) ω * (B v - B u) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [(hB.memLp_sub s t).coeFn_toLp, (hB.memLp_sub u v).coeFn_toLp] with ω h₁ h₂
      simp [h₁, h₂, mul_comm]
    _ = cov[B t - B s, B v - B u; P] := by
      rw [covariance_eq_sub (hB.memLp_sub s t) (hB.memLp_sub u v), hB.integral_sub_eval,
        zero_mul, sub_zero]
      rfl
    _ = _ := by
      rw [covariance_sub_sub (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two]
      simp [hB.covariance_eval, NNReal.coe_min]

/-- The Brownian increments over `(s, t]` with `s ≤ t` and the step functions `𝟙_(s, t]` have
the same Gram matrix. -/
lemma IsPreBrownianReal.inner_toLp_sub_eq_inner_stepIndicator (hB : IsPreBrownianReal B P)
    {s t u v : ℝ≥0} (hst : s ≤ t) (huv : u ≤ v) :
    ⟪(hB.memLp_sub s t).toLp _, (hB.memLp_sub u v).toLp _⟫_ℝ =
      ⟪stepIndicator s t, stepIndicator u v⟫_ℝ := by
  rw [hB.inner_toLp_sub, inner_stepIndicator]
  have hst : (s : ℝ) ≤ t := hst
  have huv : (u : ℝ) ≤ v := huv
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma IsPreBrownianReal.existsUnique_wienerIntegral (hB : IsPreBrownianReal B P) :
    ∃! L : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2},
        L (stepIndicator p.1.1 p.1.2) = (hB.memLp_sub p.1.1 p.1.2).toLp _ :=
  exists_unique_linearIsometry_apply_eq_of_inner_eq
    (fun p q ↦ (hB.inner_toLp_sub_eq_inner_stepIndicator p.2 q.2).symm)
    topologicalClosure_span_stepIndicator

/-- The Wiener integral of a pre-Brownian motion `B`: the linear isometry `L²((0, ∞)) → L²(P)`
sending the step function `𝟙_(s, t]` to the increment `B t - B s`. -/
noncomputable def IsPreBrownianReal.wienerIntegral (hB : IsPreBrownianReal B P) :
    Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  hB.existsUnique_wienerIntegral.exists.choose

lemma IsPreBrownianReal.wienerIntegral_stepIndicator (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    hB.wienerIntegral (stepIndicator s t) = (hB.memLp_sub s t).toLp _ :=
  hB.existsUnique_wienerIntegral.exists.choose_spec ⟨(s, t), hst⟩

lemma IsPreBrownianReal.wienerIntegral_stepIndicator_ae_eq (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) : hB.wienerIntegral (stepIndicator s t) =ᵐ[P] B t - B s := by
  rw [hB.wienerIntegral_stepIndicator hst]
  exact (hB.memLp_sub s t).coeFn_toLp

/-- The Wiener integral is the only linear isometry sending `𝟙_(s, t]` to `B t - B s`. -/
lemma IsPreBrownianReal.eq_wienerIntegral (hB : IsPreBrownianReal B P)
    {L : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 P}
    (hL : ∀ s t : ℝ≥0, s ≤ t → L (stepIndicator s t) = (hB.memLp_sub s t).toLp _) :
    L = hB.wienerIntegral :=
  hB.existsUnique_wienerIntegral.unique (fun p ↦ hL _ _ p.2)
    hB.existsUnique_wienerIntegral.exists.choose_spec

/-- The Wiener integral of `f` is a centred Gaussian random variable with variance `‖f‖²`. -/
theorem IsPreBrownianReal.hasLaw_wienerIntegral (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasLaw (hB.wienerIntegral f) (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine (denseRange_linearCombination topologicalClosure_span_stepIndicator).induction_on f
    (isSeqClosed_iff_isClosed.1 fun g z hg hz ↦ ?_) fun v ↦ ?_
  · have := hasLaw_gaussianReal_of_tendsto (X := fun n ↦ hB.wienerIntegral (g n))
      (Z := hB.wienerIntegral z) (fun n ↦ by simpa using hg n)
      ((hB.wienerIntegral.continuous.tendsto z).comp hz)
    simpa using this
  · let y (p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}) : Lp ℝ 2 P := (hB.memLp_sub p.1.1 p.1.2).toLp _
    have hW : hB.wienerIntegral (linearCombination ℝ (fun p ↦ stepIndicator p.1.1 p.1.2) v) =
        linearCombination ℝ y v := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add g h hg hh => simp only [map_add, hg, hh]
      | single p c => simp [linearCombination_single, hB.wienerIntegral_stepIndicator p.2, y]
    have hY : IsGaussianProcess
        (fun (p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}) ω ↦ B p.1.2 ω - B p.1.1 ω) P := by
      classical
      exact hB.isGaussianProcess.of_isGaussianProcess fun p ↦
        ⟨{p.1.1, p.1.2}, .proj ⟨p.1.2, by simp⟩ - .proj ⟨p.1.1, by simp⟩,
          fun ω ↦ by simp [Finset.restrict]⟩
    have hsum : ⇑(linearCombination ℝ y v) =ᵐ[P]
        fun ω ↦ ∑ p ∈ v.support, v p * (B p.1.2 ω - B p.1.1 ω) := by
      have h (p : {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}) :
          ⇑(v p • y p) =ᵐ[P] fun ω ↦ v p * (B p.1.2 ω - B p.1.1 ω) := by
        filter_upwards [Lp.coeFn_smul (v p) (y p), (hB.memLp_sub p.1.1 p.1.2).coeFn_toLp]
          with ω h₁ h₂
        simp [h₁, h₂, y]
      rw [linearCombination_apply, Finsupp.sum]
      filter_upwards [Lp.coeFn_finsetSum v.support fun p ↦ v p • y p,
        (eventually_all_finset v.support).2 fun p _ ↦ h p] with ω h₁ h₂
      rw [h₁, Finset.sum_apply]
      exact Finset.sum_congr rfl h₂
    rw [← LinearIsometry.nnnorm_map hB.wienerIntegral, hW]
    refine hasLaw_gaussianReal_nnnorm_sq_of_hasGaussianLaw ?_ ?_
    · simpa using ((hY.smul ⇑v).hasGaussianLaw_fun_sum (I := v.support)).congr hsum.symm
    · rw [integral_congr_ae hsum, integral_finsetSum _ fun p _ ↦
        ((hB.memLp_sub p.1.1 p.1.2).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [integral_const_mul, show ∫ ω, B p.1.2 ω - B p.1.1 ω ∂P = 0 from
          hB.integral_sub_eval _ _, mul_zero]

end Brownian

end ProbabilityTheory
