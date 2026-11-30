-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumInfimumPairLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:14:45.592282+00:00
-- url     : https://prove2.me/submissions/96ceb995-1193-418d-b076-4184c1aefd5c

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_29.hex_8d.Thm_Kyprianou_Ch03_supInfDuality_dyadicPairLaw
import Theorems.hex_bf.hex_2d.Thm_Kyprianou_Ch03_supInfDuality_of_dyadicPairLaws
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∀ t : NNReal, 0 < t →
      Measure.map (fun w =>
        (runningMaximum X t w, runningMaximum X t w - X t w)) P =
      Measure.map (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) P := by
  intro t ht
  let Y : NNReal → Omega → Real := fun s w => if s = 0 then 0 else X s w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have he := Kyprianou.Ch03.supInfDuality_of_dyadicPairLaws P Y hY t ht
    (fun n => Kyprianou.Ch03.supInfDuality_dyadicPairLaw P Y hY t ht n)
  have hEq : ∀ᵐ w ∂P, (fun s => Y s w) = (fun s => X s w) := by
    filter_upwards [hX.2.1] with w hw
    funext s
    by_cases hs : s = 0
    · simp [Y, hs, hw]
    · simp [Y, hs]
  have hleft : (fun w => (runningMaximum X t w, runningMaximum X t w - X t w))
      =ᵐ[P] (fun w => let a := LevyExtrema.SBA.runSup (fun s => Y s w) t
        (a, a - Y t w)) := by
    filter_upwards [hEq] with w hw
    have htEq := congrFun hw t
    simp only [hw, htEq]
    simp [runningMaximum, LevyExtrema.SBA.runSup, Set.image_eq_range]
  have hright : (fun w => let b := sInf ((fun s : NNReal => Y s w) '' Set.Icc 0 t)
      (Y t w - b, -b)) =ᵐ[P] (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) := by
    filter_upwards [hEq] with w hw
    have htEq := congrFun hw t
    simp only [hw, htEq]
  exact (Measure.map_congr hleft).trans (he.trans (Measure.map_congr hright))
