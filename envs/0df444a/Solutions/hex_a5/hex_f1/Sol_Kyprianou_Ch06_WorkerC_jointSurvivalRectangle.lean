-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.jointSurvivalRectangle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:32:02.875038+00:00
-- url     : https://prove2.me/submissions/b6f5580d-af2f-411a-9818-9c4a702b042a

import Theorems.hex_98.hex_c9.Thm_Kyprianou_Ch06_WorkerC_survivalLifetimeRestrictedFactorisation
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The past coordinate law and lifetime factor on every lifetime region
contained in strict survival of the horizon. -/
theorem solution {Omega E : Type} [m : MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (H : NNReal) (Y : Omega → E) (hY : @Measurable Omega E (F H) inferInstance Y)
    (Q : Measure E)
    (hLaw : Q = ((P {w | H < T w})⁻¹ • P.restrict {w | H < T w}).map Y)
    (C : Set E) (hC : MeasurableSet C) (B : Set NNReal) (hB : MeasurableSet B)
    (hBH : B ⊆ Ioi H) :
    P {w | Y w ∈ C ∧ T w ∈ B} = Q C * (P.map T) B := by
  classical
  let D := Y ⁻¹' C
  let S : Set Omega := {w | H < T w}
  have hD := hY hC
  have hYm := hY.mono (hFm H) le_rfl
  have hSub : T ⁻¹' B ⊆ S := fun w hw => hBH hw
  have hl := Kyprianou.Ch06.WorkerC.survivalLifetimeRestrictedFactorisation
    P F hFm T hT hPos hTail H D hD
  have he := congrArg (fun U : Measure NNReal => U B) hl
  change ((P.restrict (D ∩ S)).map T) B =
    (((P S)⁻¹ * P (D ∩ S)) • (P.restrict S).map T) B at he
  -- The scalar in the right-hand measure is the normalised mass of D.
  have hscalar : Q C = (P S)⁻¹ * P (D ∩ S) := by
    rw [hLaw,Measure.map_apply hYm hC,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (hYm hC)]
  have hLeft : T ⁻¹' B ∩ (D ∩ S) = D ∩ T ⁻¹' B := by
    ext w
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hSub h.2⟩⟩
  rw [Measure.map_apply hT hB,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hT hB,Measure.restrict_apply (hT hB),
    Measure.restrict_apply (hT hB),hLeft,inter_eq_left.mpr hSub,← hscalar] at he
  rw [Measure.map_apply hT hB]
  exact he
