/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.Auxiliary.CondExpIndep
public import BrownianMotion.Gaussian.BrownianMotion

/-!
# The Markov property of Brownian motion

The weak Markov property of a pre-Brownian motion `X` at a time `t₀` says that the shifted
process `t ↦ X (t₀ + t) - X t₀` is a pre-Brownian motion
(`IsPreBrownianReal.shift`) independent of the past `(X t)_{t ≤ t₀}`
(`IsPreBrownianReal.indepFun_shift`). We state it in terms of conditional expectation: given the
natural σ-algebra `𝓕 t₀`, the past is known and the shifted path has the law `gaussianLimit` of a
pre-Brownian motion.

## Main statements

* `IsPreBrownianReal.condExp_shift_eq_integral_gaussianLimit`: for `Y` measurable with respect to
  the natural σ-algebra at `t₀`,
  `𝔼[g (Y, (X (t₀ + t) - X t₀)_t) | 𝓕 t₀] = ∫ x, g (Y, x) ∂gaussianLimit`.
-/

@[expose] public section

open MeasureTheory Filtration
open scoped NNReal

namespace ProbabilityTheory

variable {Ω E α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace α]

/-- **Markov property of pre-Brownian motion.** Let `X` be a pre-Brownian motion with measurable
sections, `𝓕` its natural filtration, `t₀` a time, `Y` an `𝓕 t₀`-measurable random variable and
`g` a strongly measurable function such that `g (Y, (X (t₀ + t) - X t₀)_t)` is integrable. Then
`𝔼[g (Y, (X (t₀ + t) - X t₀)_t) | 𝓕 t₀] = ∫ x, g (Y, x) ∂gaussianLimit` almost surely: given the
past, `Y` is known and the shifted path keeps the law `gaussianLimit` of a pre-Brownian
motion. -/
theorem IsPreBrownianReal.condExp_shift_eq_integral_gaussianLimit (h : IsPreBrownianReal X P)
    (hX : ∀ t, Measurable (X t)) (t₀ : ℝ≥0) {Y : Ω → α}
    (hY : Measurable[natural X (fun t ↦ (hX t).stronglyMeasurable) t₀] Y)
    {g : α × (ℝ≥0 → ℝ) → E} (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω ↦ g (Y ω, fun t ↦ X (t₀ + t) ω - X t₀ ω)) P) :
    P[fun ω ↦ g (Y ω, fun t ↦ X (t₀ + t) ω - X t₀ ω) |
        natural X (fun t ↦ (hX t).stronglyMeasurable) t₀]
      =ᵐ[P] fun ω ↦ ∫ x, g (Y ω, x) ∂gaussianLimit := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hshift : Measurable fun ω (t : ℝ≥0) ↦ X (t₀ + t) ω - X t₀ ω :=
    .of_eval fun t ↦ (hX _).sub (hX _)
  rw [← ((h.shift t₀).hasLaw_gaussianLimit hshift.aemeasurable).map_eq]
  refine condExp_comp_prodMk_of_indep ((natural X fun t ↦ (hX t).stronglyMeasurable).le t₀) hY
    hshift ?_ hg hgi
  rw [natural_eq_comap]
  exact (IndepFun_iff_Indep _ _ _).1 (h.indepFun_shift t₀)

end ProbabilityTheory
