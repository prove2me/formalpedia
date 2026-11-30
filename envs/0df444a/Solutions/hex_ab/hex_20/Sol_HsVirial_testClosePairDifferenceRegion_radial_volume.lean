-- Prove2me | solution 1 for HsVirial.testClosePairDifferenceRegion_radial_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:44.040993+00:00
-- url     : https://prove2.me/submissions/65a7fbfb-495b-487d-8e79-a42497cec630

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_fe.hex_78.Thm_HsVirial_testClosePairDifferenceRegion_real_volume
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
theorem _root_.solution :
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      3 * hardSphereKappa *
        (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) := by
  let f : ℝ → ℝ := (Iio (1 : ℝ)).indicator hardSphereLens
  have hpoint :
      (fun d : HS3 => (ball (0 : HS3) 1).indicator
        (fun d => hardSphereLens ‖d‖) d) =
      (fun d : HS3 => f ‖d‖) := by
    funext d
    by_cases hd : ‖d‖ < 1
    · have hdball : d ∈ ball (0 : HS3) 1 := by
        simpa [mem_ball_iff_norm] using hd
      simp [f, hdball, hd]
    · have hdball : d ∉ ball (0 : HS3) 1 := by
        intro h
        exact hd (by simpa [mem_ball_iff_norm] using h)
      simp [f, hdball, hd]
  have hradial :
      (∫ s in Ioi (0 : ℝ),
        s ^ (Module.finrank ℝ HS3 - 1) • f s) =
        ∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    calc
      (∫ s in Ioi (0 : ℝ), s ^ 2 • f s) =
          ∫ s : ℝ, (Ioi (0 : ℝ)).indicator
            (fun s => s ^ 2 • f s) s := by
        rw [integral_indicator measurableSet_Ioi]
      _ = ∫ s : ℝ, (Ioo (0 : ℝ) 1).indicator
            (fun s => s ^ 2 * hardSphereLens s) s := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun s => by
          by_cases h0 : 0 < s <;> by_cases h1 : s < 1 <;>
            simp [f, h0, h1, smul_eq_mul])
      _ = ∫ s in Ioo (0 : ℝ) 1, s ^ 2 * hardSphereLens s :=
        integral_indicator measurableSet_Ioo
      _ = ∫ s in Ioc (0 : ℝ) 1, s ^ 2 * hardSphereLens s :=
        integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ s in (0 : ℝ)..1, s ^ 2 * hardSphereLens s :=
        (intervalIntegral.integral_of_le (by norm_num)).symm
      _ = ∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs
        ring
  calc
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      ∫ d : HS3, (ball (0 : HS3) 1).indicator
        (fun d => hardSphereLens ‖d‖) d :=
      testClosePairDifferenceRegion_real_volume
    _ = ∫ d : HS3, f ‖d‖ := by rw [hpoint]
    _ = Module.finrank ℝ HS3 •
        (volume : Measure HS3).real (ball (0 : HS3) 1) •
          (∫ s in Ioi (0 : ℝ),
            s ^ (Module.finrank ℝ HS3 - 1) • f s) := by
      exact integral_fun_norm_addHaar (volume : Measure HS3) f
    _ = 3 * hardSphereKappa *
        (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) := by
      rw [finrank_euclideanSpace_fin]
      have hradial' :
          (∫ s in Ioi (0 : ℝ), s ^ (3 - 1) • f s) =
            ∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2 := by
        simpa only [finrank_euclideanSpace_fin] using hradial
      rw [hradial']
      simp only [nsmul_eq_mul, smul_eq_mul]
      change (3 : ℝ) *
          (hardSphereKappa * (∫ s in (0 : ℝ)..1,
            hardSphereLens s * s ^ 2)) = _
      ring
end HsVirial
