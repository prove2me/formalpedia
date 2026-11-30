-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:03.036945+00:00
-- url     : https://prove2.me/submissions/694fd460-623d-48db-a9b8-a5ae3218d109

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_b0.hex_48.Thm_HsVirial_testSeparatedPairRegion_real_volume

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion =
      17 * Real.pi ^ 2 / 18 := by
  exact testSeparatedPairRegion_real_volume
end HsVirial
