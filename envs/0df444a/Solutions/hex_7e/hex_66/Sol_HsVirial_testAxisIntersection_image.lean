-- Prove2me | solution 1 for HsVirial.testAxisIntersection_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:57.346607+00:00
-- url     : https://prove2.me/submissions/395054e4-7dbc-41ce-b399-10b0abe311f3

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_a8.hex_a1.Thm_HsVirial_testNorm_axis3_sq
import Theorems.hex_f8.hex_2f.Thm_HsVirial_testAxis3_sub_axis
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
theorem _root_.solution (s : ℝ) (_hs : 0 ≤ s) :
    testSplit3 '' (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      testAxisIntersection s := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    let t := (testSplit3 y).1
    let z := (testSplit3 y).2
    have hy_eq : testAxis3 t z = y := by
      simp [t, z, testAxis3]
    have hnorm0 : ‖y‖ < (1 : ℝ) := by
      simpa only [sub_zero] using (mem_ball_iff_norm.mp hy.1)
    have hdiff : y - testAxis3 s 0 = testAxis3 (t - s) z := by
      rw [← hy_eq]
      exact testAxis3_sub_axis t s z
    have hnorm1 : ‖y - testAxis3 s 0‖ < (1 : ℝ) := by
      exact mem_ball_iff_norm.mp hy.2
    have hnorm0' : ‖testAxis3 t z‖ < (1 : ℝ) := by
      simpa [hy_eq] using hnorm0
    have hnorm1' : ‖testAxis3 (t - s) z‖ < (1 : ℝ) := by
      rw [← hdiff]
      exact hnorm1
    have hsq0 : ‖testAxis3 t z‖ ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm0'
    have hsq1 : ‖testAxis3 (t - s) z‖ ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm1'
    change t ^ 2 + ‖z‖ ^ 2 < 1 ∧ (t - s) ^ 2 + ‖z‖ ^ 2 < 1
    constructor
    · nlinarith [testNorm_axis3_sq t z]
    · nlinarith [testNorm_axis3_sq (t - s) z]
  · intro hp
    let y := testSplit3.symm p
    have hy_split : testSplit3 y = p := by
      simp [y]
    have hy0 : y ∈ ball (0 : HS3) 1 := by
      rw [mem_ball_iff_norm]
      simp only [sub_zero]
      have hnorm : ‖y‖ ^ 2 < (1 : ℝ) := by
        rw [show y = testAxis3 p.1 p.2 by simp [y, testAxis3]]
        rw [testNorm_axis3_sq]
        exact hp.1
      nlinarith [norm_nonneg y]
    have hdiff : y - testAxis3 s 0 = testAxis3 (p.1 - s) p.2 := by
      rw [show y = testAxis3 p.1 p.2 by simp [y, testAxis3]]
      exact testAxis3_sub_axis p.1 s p.2
    have hy1 : y ∈ ball (testAxis3 s 0) 1 := by
      change ‖y - testAxis3 s 0‖ < (1 : ℝ)
      have hnorm : ‖y - testAxis3 s 0‖ ^ 2 < (1 : ℝ) := by
        rw [hdiff, testNorm_axis3_sq]
        exact hp.2
      nlinarith [norm_nonneg (y - testAxis3 s 0)]
    refine ⟨y, ⟨hy0, hy1⟩, ?_⟩
    exact hy_split
end HsVirial
