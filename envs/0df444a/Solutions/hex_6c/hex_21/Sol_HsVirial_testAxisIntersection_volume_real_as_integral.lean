-- Prove2me | solution 1 for HsVirial.testAxisIntersection_volume_real_as_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:18.094591+00:00
-- url     : https://prove2.me/submissions/176078a5-4395-40ea-b484-e376da9cdb39

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_74.hex_00.Thm_HsVirial_testMeasurePreserving_split3
import Theorems.hex_c9.hex_50.Thm_HsVirial_measurableSet_testAxisIntersection
import Theorems.hex_7e.hex_66.Thm_HsVirial_testAxisIntersection_image
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving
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
theorem _root_.solution (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      ∫ t : ℝ, (volume : Measure HS2).real
        (Prod.mk t ⁻¹' testAxisIntersection s) := by
  let U : Set (ℝ × HS2) := testAxisIntersection s
  have hU : MeasurableSet U := measurableSet_testAxisIntersection s
  have hfinite : (volume : Measure (ℝ × HS2)) U ≠ ∞ := by
    have hsubset : U ⊆ closedBall (0 : ℝ × HS2) 2 := by
      intro p hp
      rw [mem_closedBall, dist_zero_right]
      have hp0 : p.1 ^ 2 < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg ‖p.2‖)) hp.1
      have hp1 : (p.1 - s) ^ 2 < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg ‖p.2‖)) hp.2
      have hpt : |p.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg p.1]
      have hpz : ‖p.2‖ ≤ 1 := by
        have hpzsq : ‖p.2‖ ^ 2 < 1 :=
          lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg p.1)) hp.1
        nlinarith [sq_nonneg ‖p.2‖]
      have hdist : dist p (0 : ℝ × HS2) ≤ ‖p.1‖ + ‖p.2‖ := by
       rw [Prod.dist_eq]
       simp only [Prod.fst_zero, Prod.snd_zero, dist_eq_norm, sub_zero]
       exact max_le_add_of_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
      have hpt' : ‖p.1‖ ≤ 1 := by
        simpa [Real.norm_eq_abs] using hpt
      have : dist p (0 : ℝ × HS2) ≤ 2 :=
        hdist.trans (by nlinarith)
      simpa [dist_eq_norm] using this
    exact (lt_of_le_of_lt (measure_mono hsubset)
      (isCompact_closedBall (0 : ℝ × HS2) 2).measure_lt_top).ne
  have hF : Integrable (U.indicator (fun _ : ℝ × HS2 => (1 : ℝ)))
      (volume : Measure (ℝ × HS2)) := by
    exact (integrableOn_const hfinite).integrable_indicator hU
  have hU3 : MeasurableSet
      (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) :=
    measurableSet_ball.inter measurableSet_ball
  have hvol : (volume : Measure (ℝ × HS2)) U =
      (volume : Measure HS3)
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) := by
    change (volume : Measure (ℝ × HS2)) (testAxisIntersection s) = _
    rw [← testAxisIntersection_image s hs]
    exact measure_image_eq_of_measurePreserving testSplit3
      testMeasurePreserving_split3 hU3
  calc
    (volume : Measure HS3).real
        (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      (volume : Measure (ℝ × HS2)).real U := by
        exact congrArg ENNReal.toReal hvol |>.symm
    _ = ∫ p : ℝ × HS2, U.indicator (fun _ => (1 : ℝ)) p := by
      symm
      exact integral_indicator_one hU
    _ = ∫ t : ℝ, ∫ z : HS2, U.indicator (fun _ => (1 : ℝ)) (t, z) := by
      exact integral_prod _ hF
    _ = ∫ t : ℝ, (volume : Measure HS2).real
        (Prod.mk t ⁻¹' U) := by
      apply integral_congr_ae
      filter_upwards with t
      exact integral_indicator_one (hU.preimage measurable_prodMk_left)
end HsVirial
