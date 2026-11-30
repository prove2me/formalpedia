-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageFiniteNullMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:59:06.448437+00:00
-- url     : https://prove2.me/submissions/a760f255-9687-4cab-8bd4-03f95d2a7a6d

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta : Real) (hKilled : IsKilledSubordinator P Y death eta)
    (x : Real) (hx : 0 ≤ x) :
      NullMeasurableSet {w : Omega | PassageFinite Y death x w} P := by
  obtain ⟨T, hTm, hT⟩ := monotonePassageClockNonnegativeV1 x hx
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hd : AEMeasurable (fun w => (death w : ENNReal)) P :=
    hKilled.2.2.1.aemeasurable
  have hA : NullMeasurableSet {w | T (W w) < (death w : ENNReal)} P :=
    nullMeasurableSet_lt (hTm.comp_aemeasurable hW) hd
  apply hA.congr
  filter_upwards [hKilled.1.2] with w hw
  apply propext
  have hk := strictKilledClockFromUnkilledV1 Y death x w (T (W w))
    (hT _ hw (congrFun hKilled.1.1.start_zero w))
  change T (W w) < (death w : ENNReal) ↔
    (strictUpcrossing Y death x w : ENNReal) ≠ ⊤
  rw [hk]
  by_cases h : T (W w) < (death w : ENNReal)
  · simp [h]
    exact ne_of_lt (lt_of_lt_of_le h (le_top : (death w : ENNReal) ≤ ⊤))
  · simp [h]
    rfl
