-- Prove2me | solution 1 for HsVirial.testAxisIntersection_section
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:39.246291+00:00
-- url     : https://prove2.me/submissions/6694c08c-5a02-4a9e-b073-419ba099d77d

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_5f.hex_c1.Thm_HsVirial_testMem_ball_sqrt_max_iff
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s t : ℝ) :
    Prod.mk t ⁻¹' testAxisIntersection s =
      ball (0 : HS2) (testSectionRadius s t) := by
  ext z
  change (t ^ 2 + ‖z‖ ^ 2 < 1 ∧
    (t - s) ^ 2 + ‖z‖ ^ 2 < 1) ↔
    z ∈ ball (0 : HS2) (testSectionRadius s t)
  rw [testSectionRadius, mem_ball_iff_norm, sub_zero, lt_min_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by simpa only [sub_zero] using
        (mem_ball_iff_norm.mp ((testMem_ball_sqrt_max_iff t z).mpr h0)),
      by simpa only [sub_zero] using
        (mem_ball_iff_norm.mp ((testMem_ball_sqrt_max_iff (t - s) z).mpr h1))⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(testMem_ball_sqrt_max_iff t z).mp
        (mem_ball_iff_norm.mpr (by simpa only [sub_zero] using h0)),
      (testMem_ball_sqrt_max_iff (t - s) z).mp
        (mem_ball_iff_norm.mpr (by simpa only [sub_zero] using h1))⟩
end HsVirial
