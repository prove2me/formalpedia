-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereForkEvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:07.353194+00:00
-- url     : https://prove2.me/submissions/7aebbe39-e0d9-413c-aabc-2f25d8af9823

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Theorems.hex_29.hex_b4.Thm_HsVirial_measurableSet_hardSphereTreeRegion
import Theorems.hex_f8.hex_05.Thm_HsVirial_continuous_hardSpherePosition


set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (a b c : Fin k) :
    MeasurableSet (hardSphereForkEvent T a b c) := by
  apply (measurableSet_hardSphereTreeRegion T).inter
  change MeasurableSet ((fun r : HardSphereConfiguration k 3 =>
    ‖hardSpherePosition r b - hardSpherePosition r c‖) ⁻¹' Iio (1 : ℝ))
  apply MeasurableSet.preimage measurableSet_Iio
  exact (continuous_norm.comp
    ((continuous_hardSpherePosition b).sub
      (continuous_hardSpherePosition c))).measurable
end HsVirial
