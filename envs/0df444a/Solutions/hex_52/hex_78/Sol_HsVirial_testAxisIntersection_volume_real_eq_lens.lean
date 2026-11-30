-- Prove2me | solution 1 for HsVirial.testAxisIntersection_volume_real_eq_lens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:22.978795+00:00
-- url     : https://prove2.me/submissions/4a56ea4c-78d1-4ae6-9f5a-26c6135e7655

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_40.hex_ea.Thm_HsVirial_testAxisIntersection_section_integral_eq_lens
import Theorems.hex_21.hex_92.Thm_HsVirial_testAxisIntersection_section_volume_real
import Theorems.hex_6c.hex_21.Thm_HsVirial_testAxisIntersection_volume_real_as_integral

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      hardSphereLens s := by
  calc
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      ∫ t : ℝ, (volume : Measure HS2).real
        (Prod.mk t ⁻¹' testAxisIntersection s) :=
      testAxisIntersection_volume_real_as_integral s hs0
    _ = ∫ t : ℝ, Real.pi * testSectionRadius s t ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun t => testAxisIntersection_section_volume_real s t)
    _ = hardSphereLens s :=
      testAxisIntersection_section_integral_eq_lens s hs0 hs1
end HsVirial
