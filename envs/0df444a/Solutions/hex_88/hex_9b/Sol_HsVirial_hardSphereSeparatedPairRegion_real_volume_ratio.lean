-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_real_volume_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:39.630447+00:00
-- url     : https://prove2.me/submissions/2fde1e82-8b0e-4fbe-af67-f39616c4f917

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_a5.hex_3e.Thm_HsVirial_hardSphereSeparatedPairRegion_real_volume
import Theorems.hex_1b.hex_07.Thm_HsVirial_hardSphereSeparatedVolume_ratio_identity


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
      (17 / 32 : ℝ) * hardSphereKappa ^ 2 := by
  rw [hardSphereSeparatedPairRegion_real_volume, hardSphereSeparatedVolume_ratio_identity]
end HsVirial
