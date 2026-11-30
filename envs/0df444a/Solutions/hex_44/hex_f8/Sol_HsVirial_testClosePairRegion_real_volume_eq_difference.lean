-- Prove2me | solution 1 for HsVirial.testClosePairRegion_real_volume_eq_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:59.042202+00:00
-- url     : https://prove2.me/submissions/19ea2ff7-caf0-41b5-af7f-f18e23d38aa5

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_c7.hex_0d.Thm_HsVirial_testMeasurePreserving_pairDifferencePositionMap
import Theorems.hex_3c.hex_50.Thm_HsVirial_measurableSet_testClosePairDifferenceRegion
import Theorems.hex_3a.hex_5d.Thm_HsVirial_testPairDifferencePositionMap_preimage_close

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
      (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion := by
  have hmap := testMeasurePreserving_pairDifferencePositionMap
  have hU := measurableSet_testClosePairDifferenceRegion
  have hmeasure : (volume : Measure (HS3 × HS3))
      (testPairDifferencePositionMap ⁻¹' testClosePairDifferenceRegion) =
      volume testClosePairDifferenceRegion := by
    rw [← Measure.map_apply hmap.measurable hU, hmap.map_eq]
  calc
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
        (volume : Measure (HS3 × HS3)).real
          (testPairDifferencePositionMap ⁻¹' testClosePairDifferenceRegion) := by
      rw [testPairDifferencePositionMap_preimage_close]
    _ = (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion := congrArg ENNReal.toReal hmeasure
end HsVirial
