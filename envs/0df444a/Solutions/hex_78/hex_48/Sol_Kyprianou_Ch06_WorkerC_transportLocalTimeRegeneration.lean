-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.transportLocalTimeRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:25:27.305293+00:00
-- url     : https://prove2.me/submissions/75859041-be9c-4a62-979b-ca2ad2aa3fb3

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Regeneration is preserved by a measurable path transformation
that agrees almost surely with the original and restarted triples. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (G : (NNReal → Real × Real × NNReal) → (NNReal → Real × Real × NNReal))
    (hG : Measurable G)
    (hOrig : ∀ᵐ w ∂P, G (OriginalLocalTimeTriple X L w) =
      OriginalLocalTimeTriple X A w)
    (hShift : ∀ T : Omega → WithTop NNReal, IsStopTime F T →
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 →
      ∀ᵐ w ∂P, T w ≠ ⊤ → G (ShiftedLocalTimeTriple X L T w) =
        ShiftedLocalTimeTriple X A T w) :
    LocalTimeRegeneration P F X A := by
  intro T hT hContact D hD B hB
  have h := hReg T hT hContact D hD (G ⁻¹' B) (hG hB)
  have hleft : {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ G ⁻¹' B}
      =ᵐ[P] {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X A T w ∈ B} := by
    filter_upwards [hShift T hT hContact] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ D ∧ G (ShiftedLocalTimeTriple X L T w) ∈ B) ↔
      (T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X A T w ∈ B)
    by_cases hf : T w = ⊤
    · simp [hf]
    · rw [hw hf]
  have hright : {w | OriginalLocalTimeTriple X L w ∈ G ⁻¹' B}
      =ᵐ[P] {w | OriginalLocalTimeTriple X A w ∈ B} := by
    filter_upwards [hOrig] with w hw
    change (G (OriginalLocalTimeTriple X L w) ∈ B) = (OriginalLocalTimeTriple X A w ∈ B)
    rw [hw]
  rwa [measure_congr hleft,measure_congr hright] at h
