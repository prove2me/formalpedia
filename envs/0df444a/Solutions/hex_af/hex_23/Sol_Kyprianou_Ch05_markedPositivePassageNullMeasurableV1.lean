-- Prove2me | solution 1 for Kyprianou.Ch05.markedPositivePassageNullMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:45:22.775422+00:00
-- url     : https://prove2.me/submissions/a2f40fb8-dbd5-44e1-bd6c-2748318163de

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_75.hex_10.Thm_Kyprianou_Ch05_monotonePassageEventBorelFromClockV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Null measurability of the marked positive passage event. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAp : A ⊆ Ioi 0) (hBp : B ⊆ Icc 0 x) :
    NullMeasurableSet {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ A ∧
      passageUndershoot Y Yleft death x w ∈ B} P := by
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockBorelV1 x hx
  obtain ⟨C,hC,hEvent,_⟩ := monotonePassageEventBorelFromClockV1
    P Y Yleft death 0 hKilled hLeft x hx A B hA hB hAp hBp T hTm hT
  let W : Omega → (NNReal → Real) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  let E : Set ((NNReal → Real) × WithTop NNReal) :=
    {z | z.1 ∈ C ∧ T z.1 < z.2}
  have hE : MeasurableSet E := (hC.preimage measurable_fst).inter
    (measurableSet_lt (hTm.comp measurable_fst) measurable_snd)
  have hM := (hW.prodMk hKilled.2.2.1.aemeasurable).nullMeasurableSet_preimage hE
  exact hM.congr hEvent.symm
