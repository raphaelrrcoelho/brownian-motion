/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic

/-!
# Conditional expectation of a function of a known and an independent variable

If `Y` is measurable with respect to a σ-algebra `m` and `Z` is independent of `m`, then given `m`
the variable `Y` is known and `Z` keeps its law: `𝔼[g (Y, Z) | m] = ∫ z, g (Y, z) ∂(law Z)`.
This is the *freezing lemma* (or independence lemma). It is the conditional counterpart of
Fubini's theorem for the product law of two independent variables.

## Main statements

* `MeasureTheory.map_restrict_prodMk_of_indep`: on an event of `m`, the joint law of `(Y, Z)` is
  the product of the law of `Y` on that event and the law of `Z`.
* `MeasureTheory.condExp_comp_prodMk_of_indep`: the freezing lemma.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

variable {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} {P : Measure Ω} {Y : Ω → α} {Z : Ω → β}

/-- If `Y` is `m`-measurable and `Z` is independent of `m`, then on an event `s` of `m` the joint
law of `(Y, Z)` under `P.restrict s` is the product of the law of `Y` under `P.restrict s` and
the law of `Z` under `P`. -/
lemma map_restrict_prodMk_of_indep [IsFiniteMeasure P] (hm : m ≤ mΩ) (hY : Measurable[m] Y)
    (hZ : Measurable Z) (h : Indep (MeasurableSpace.comap Z mβ) m P) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    (P.restrict s).map (fun ω ↦ (Y ω, Z ω)) = ((P.restrict s).map Y).prod (P.map Z) := by
  have hY' : Measurable Y := hY.mono hm le_rfl
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply (hY'.prodMk hZ) (hA.prod hB), Measure.map_apply hY' hA,
    Measure.map_apply hZ hB, Measure.restrict_apply' (hm s hs), Measure.restrict_apply' (hm s hs),
    Set.mk_preimage_prod, Set.inter_right_comm,
    Set.inter_comm _ (Z ⁻¹' B), mul_comm]
  exact (Indep_iff _ _ _).1 h _ _ ⟨B, hB, rfl⟩ ((hY hA).inter hs)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]

/-- **Freezing lemma.** If `Y` is `m`-measurable and `Z` is independent of `m`, then for `g`
strongly measurable with `g (Y, Z)` integrable,
`𝔼[g (Y, Z) | m] = ∫ z, g (Y, z) ∂(law Z)` almost surely. -/
theorem condExp_comp_prodMk_of_indep (hm : m ≤ mΩ) (hY : Measurable[m] Y) (hZ : Measurable Z)
    (h : Indep (MeasurableSpace.comap Z mβ) m P) {g : α × β → E} (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω ↦ g (Y ω, Z ω)) P) :
    P[fun ω ↦ g (Y ω, Z ω) | m] =ᵐ[P] fun ω ↦ ∫ z, g (Y ω, z) ∂(P.map Z) := by
  have hY' : Measurable Y := hY.mono hm le_rfl
  have hG : StronglyMeasurable fun y ↦ ∫ z, g (y, z) ∂(P.map Z) := hg.integral_prod_right'
  -- on each event of `m`, `g` is integrable against the product law
  have hgs {s : Set Ω} (hs : MeasurableSet[m] s) :
      Integrable g (((P.restrict s).map Y).prod (P.map Z)) := by
    rw [← map_restrict_prodMk_of_indep hm hY hZ h hs]
    exact (integrable_map_measure hg.aestronglyMeasurable
      (hY'.prodMk hZ).aemeasurable).2 hgi.restrict
  have hGi : Integrable (fun ω ↦ ∫ z, g (Y ω, z) ∂(P.map Z)) P := by
    have := (hgs (@MeasurableSet.univ _ m)).integral_prod_left
    rw [Measure.restrict_univ] at this
    exact this.comp_measurable hY'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun _ _ _ ↦ hGi.integrableOn)
    (fun s hs _ ↦ ?_) (hG.comp_measurable hY).aestronglyMeasurable).symm
  calc ∫ ω in s, ∫ z, g (Y ω, z) ∂(P.map Z) ∂P
      _ = ∫ y, ∫ z, g (y, z) ∂(P.map Z) ∂((P.restrict s).map Y) :=
        (integral_map hY'.aemeasurable hG.aestronglyMeasurable).symm
      _ = ∫ p, g p ∂((P.restrict s).map fun ω ↦ (Y ω, Z ω)) := by
        rw [map_restrict_prodMk_of_indep hm hY hZ h hs, integral_prod g (hgs hs)]
      _ = ∫ ω in s, g (Y ω, Z ω) ∂P :=
        integral_map (hY'.prodMk hZ).aemeasurable hg.aestronglyMeasurable

end MeasureTheory
