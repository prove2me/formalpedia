-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.killedClockAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:33:32.296208+00:00
-- url     : https://prove2.me/submissions/76754789-f3e1-4cbd-9ecb-c61378ccc6f2

import Mathlib
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    AEMeasurable (fun w => (strictUpcrossing Y death x w : ENNReal)) P := by
  classical
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockNonnegativeV1 x hx
  let W : Ω → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y
      hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hTa : AEMeasurable (fun w => T (W w)) P := hTm.comp_aemeasurable hW
  let S := hTa.mk (fun w => T (W w))
  have hSm : Measurable S := hTa.measurable_mk
  have hd : Measurable (fun w => (death w : ENNReal)) := hKilled.2.2.1
  have hM : Measurable (fun w => if S w < (death w : ENNReal) then S w else ⊤) :=
    Measurable.ite (measurableSet_lt hSm hd) hSm measurable_const
  apply hM.aemeasurable.congr
  filter_upwards [hTa.ae_eq_mk, hKilled.1.2] with w hw hm
  have hk := strictKilledClockFromUnkilledV1 Y death x w (T (W w))
    (hT _ hm (congrFun hKilled.1.1.start_zero w))
  change T (W w) = S w at hw
  rw [hk, hw]
