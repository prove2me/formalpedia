-- Prove2me | solution 1 for HsVirial.testBallIntersection_real_volume_eq_lens_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:14.439997+00:00
-- url     : https://prove2.me/submissions/3552b355-1c54-4cfd-bde4-9578735662eb

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_52.hex_78.Thm_HsVirial_testAxisIntersection_volume_real_eq_lens
import Theorems.hex_fc.hex_85.Thm_HsVirial_testAxis3_norm
import Theorems.hex_c0.hex_e2.Thm_HsVirial_testBallIntersection_image_linearIsometry
import Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (d : HS3)
    (hd : ‖d‖ ≤ 1) :
    (volume : Measure HS3).real (ball (0 : HS3) 1 ∩ ball d 1) =
      hardSphereLens ‖d‖ := by
  let axis : HS3 := testAxis3 ‖d‖ 0
  let R : HS3 ≃ₗᵢ[ℝ] HS3 :=
    (ℝ ∙ (d - axis))ᗮ.reflection
  have haxis : ‖axis‖ = ‖d‖ := by
    exact testAxis3_norm ‖d‖ (norm_nonneg d)
  have hRd : R d = axis := by
    exact Submodule.reflection_sub haxis.symm
  have hR0 : R 0 = (0 : HS3) := map_zero R
  let e : HS3 ≃ᵐ HS3 := R.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e
      (volume : Measure HS3) (volume : Measure HS3) := by
    change MeasurePreserving R volume volume
    exact R.measurePreserving
  have himage : e '' (ball (0 : HS3) 1 ∩ ball d 1) =
      ball (0 : HS3) 1 ∩ ball axis 1 := by
    change R '' (ball (0 : HS3) 1 ∩ ball d 1) = _
    rw [testBallIntersection_image_linearIsometry R d, hR0, hRd]
  have hsource : MeasurableSet (ball (0 : HS3) 1 ∩ ball d 1) :=
    measurableSet_ball.inter measurableSet_ball
  calc
    (volume : Measure HS3).real (ball (0 : HS3) 1 ∩ ball d 1) =
        (volume : Measure HS3).real
          (e '' (ball (0 : HS3) 1 ∩ ball d 1)) := by
      exact (congrArg ENNReal.toReal
        (measure_image_eq_of_measurePreserving e he hsource)).symm
    _ = (volume : Measure HS3).real (ball (0 : HS3) 1 ∩ ball axis 1) := by
      rw [himage]
    _ = hardSphereLens ‖d‖ := by
      exact testAxisIntersection_volume_real_eq_lens ‖d‖
        (norm_nonneg d) hd
end HsVirial
