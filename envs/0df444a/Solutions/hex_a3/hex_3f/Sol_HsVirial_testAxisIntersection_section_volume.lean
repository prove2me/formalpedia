-- Prove2me | solution 1 for HsVirial.testAxisIntersection_section_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:02.006946+00:00
-- url     : https://prove2.me/submissions/74580f4e-6f16-4177-bdb0-7f518f64a7cc

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_56.hex_80.Thm_HsVirial_testAxisIntersection_section

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s t : ℝ) :
    volume (Prod.mk t ⁻¹' testAxisIntersection s) =
      (ENNReal.ofReal (testSectionRadius s t)) ^ 2 * ENNReal.ofReal Real.pi := by
  rw [testAxisIntersection_section, EuclideanSpace.volume_ball_fin_two]
end HsVirial
