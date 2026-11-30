-- Prove2me | solution 1 for HsVirial.testNorm_axis3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:58.482021+00:00
-- url     : https://prove2.me/submissions/45aa70c0-b34d-45a3-9669-a2fd764424e1

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_a8.hex_a1.Thm_HsVirial_testNorm_axis3_sq

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ) (y : HS2) (_hs : 0 ≤ s) :
    ‖testAxis3 s y‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  exact testNorm_axis3_sq s y
end HsVirial
