-- Prove2me | solution 1 for killedReferenceTailRectanglesFromIndependentRestrictionsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:07:41.90277+00:00
-- url     : https://prove2.me/submissions/527b3ede-784c-4132-9fd9-fa3fc4c01b7d

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E J : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nf Nk : Ω → Measure (NNReal × E))
    (hf : Measurable Nf) (hk : Measurable Nk)
    (hInd : Measure.map (fun w => (Nf w,Nk w)) P =
      (Measure.map Nf P).prod (Measure.map Nk P))
    (L : Ω → WithTop NNReal) (mark : Ω → J)
    (config : Ω → Measure (NNReal × E))
    (hPrior : ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < L w →
      (config w).restrict {a | a.1 ≤ s} = (Nf w).restrict {a | a.1 ≤ s})
    (hTrace : ∀ (t : NNReal) (C : Set J), MeasurableSet C →
      ∃ B : Set (Measure (NNReal × E)), MeasurableSet B ∧
        ∀ᵐ w ∂P, Nk w ∈ B ↔ ((t : WithTop NNReal) < L w ∧ mark w ∈ C))
    (s t : NNReal) (hst : s ≤ t)
    (A : Set (Measure (NNReal × E))) (hA : MeasurableSet A)
    (C : Set J) (hC : MeasurableSet C) :
    P {w | (t : WithTop NNReal) < L w ∧
      (config w).restrict {a | a.1 ≤ s} ∈ A ∧ mark w ∈ C} =
      P {w | (Nf w).restrict {a | a.1 ≤ s} ∈ A} *
      P {w | (t : WithTop NNReal) < L w ∧ mark w ∈ C} := by
  let E' := NNReal × E
  let R : Set E' := {a | a.1 ≤ s}
  let f : Measure E' → Measure E' := fun μ => μ.restrict R
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hmap : Measurable f := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [f,Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hR)
  obtain ⟨B,hB,hEq⟩ := hTrace t C hC
  let D := f ⁻¹' A
  have hD : MeasurableSet D := hmap hA
  letI : IsProbabilityMeasure (Measure.map Nk P) := Measure.isProbabilityMeasure_map hk.aemeasurable
  have h := congrArg (fun μ : Measure (Measure E' × Measure E') => μ (D ×ˢ B)) hInd
  change (Measure.map (fun w => (Nf w,Nk w)) P) (D ×ˢ B) =
    ((Measure.map Nf P).prod (Measure.map Nk P)) (D ×ˢ B) at h
  rw [Measure.map_apply (hf.prodMk hk) (hD.prod hB),Measure.prod_prod,
    Measure.map_apply hf hD,Measure.map_apply hk hB] at h
  have hL : P ((fun w => (Nf w,Nk w)) ⁻¹' (D ×ˢ B)) =
      P {w | (t : WithTop NNReal) < L w ∧ (config w).restrict R ∈ A ∧ mark w ∈ C} := by
    apply measure_congr
    filter_upwards [hEq,hPrior s] with w he hPrior
    apply propext
    change ((Nf w).restrict R ∈ A ∧ Nk w ∈ B) ↔
      ((t : WithTop NNReal) < L w ∧ (config w).restrict R ∈ A ∧ mark w ∈ C)
    rw [he]
    constructor
    · rintro ⟨hA,hL,hC⟩
      rw [← hPrior ((WithTop.coe_le_coe.mpr hst).trans_lt hL)] at hA
      exact ⟨hL,hA,hC⟩
    · rintro ⟨hL,hA,hC⟩
      rw [hPrior ((WithTop.coe_le_coe.mpr hst).trans_lt hL)] at hA
      exact ⟨hA,hL,hC⟩
  have hRight : P (Nk ⁻¹' B) = P {w | (t : WithTop NNReal) < L w ∧ mark w ∈ C} := by
    apply measure_congr
    filter_upwards [hEq] with w hw
    exact propext hw
  rw [hL,hRight] at h
  exact h
