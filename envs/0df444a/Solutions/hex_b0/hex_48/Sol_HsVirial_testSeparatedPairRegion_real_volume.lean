-- Prove2me | solution 1 for HsVirial.testSeparatedPairRegion_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:15.623001+00:00
-- url     : https://prove2.me/submissions/56093785-0717-4f7b-b2a5-1c1b20b2aade

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_e0.hex_0c.Thm_HsVirial_testClosePairRegion_real_volume
import Theorems.hex_bd.hex_88.Thm_HsVirial_hardSphereKappa_eq
import Theorems.hex_04.hex_94.Thm_HsVirial_hardSphereSeparatedPairRegion_real_add_close_volume


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HS3 × HS3)).real hardSphereSeparatedPairRegion =
      17 * Real.pi ^ 2 / 18 := by
  have hsum := hardSphereSeparatedPairRegion_real_add_close_volume
  rw [testClosePairRegion_real_volume, hardSphereKappa_eq] at hsum
  linarith
end HsVirial
