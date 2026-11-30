-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:14:10.168459+00:00
-- url     : https://prove2.me/submissions/e2eb7768-113f-470d-93a0-f532143b7ce0

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_f7.hex_8f.Thm_Kyprianou_Ch04_shiftedIsLevyProcessV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) (s : NNReal) :
    P.map (fun w t => X (s + t) w - X s w) = P.map (fun w t => X t w) := by
  obtain ⟨Y, hY, hm, he⟩ :=
    Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  let Z : NNReal → Omega → Real := fun t w => Y (s + t) w - Y s w
  have hZ := Kyprianou.Ch04.shiftedIsLevyProcessV1 P Y hY s
  have hYS := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P Y hY hm
  have hZS : Kyprianou.Ch06.IsRealLevyProcess P Z :=
    Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P Z hZ
      (fun t => (hm (s+t)).sub (hm s))
  have h := Kyprianou.Ch06.Bridges.realSourceWholePathLawEq
    P P Z Y hZS hYS (fun t => hYS.2.2.1 s t)
  have h1 : (fun w t => X (s+t) w - X s w) =ᵐ[P] (fun w t => Z t w) := by
    filter_upwards [he] with w hw
    funext t
    simp only [Z, hw]
  have h2 : (fun w t => Y t w) =ᵐ[P] (fun w t => X t w) := by
    filter_upwards [he] with w hw
    exact funext hw
  rw [Measure.map_congr h1, h, Measure.map_congr h2]
