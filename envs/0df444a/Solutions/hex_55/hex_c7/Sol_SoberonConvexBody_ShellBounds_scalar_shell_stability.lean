-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.scalar_shell_stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:56:36.849997+00:00
-- url     : https://prove2.me/submissions/a0112712-a1b2-49ee-bcec-528ef3517d67

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Theorems.hex_dd.hex_d7.Thm_SoberonConvexBody_ShellBounds_changed_character_mem_shellStrips
import Theorems.hex_89.hex_99.Thm_SoberonConvexBody_ShellBounds_walsh_quadrilateral_le
import Theorems.hex_ad.hex_6d.Thm_SoberonConvexBody_ShellBounds_measurableSet_radialSet
import Theorems.hex_3f.hex_de.Thm_SoberonConvexBody_ShellBounds_measurableSet_shellStrips
import Theorems.hex_90.hex_f4.Thm_SoberonConvexBody_ShellBounds_radialSet_subset_ball_two
import Theorems.hex_f0.hex_fb.Thm_SoberonConvexBody_ShellBounds_volume_shellStrips_le
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (tau eps B M : Real) (hB : 0 < B) (hM : 0 < M)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (hoff : forall i, |c.offset i| ≤ M*|eps|)
    (hnormal : forall i, norm (c.normal i - q i) ≤ M*|eps|)
    (I : Walsh4.Index) :
    |(walsh (radialMeasure tau eps) c I -
        walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c I) -
      (walsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ I -
        walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩ I)|
      ≤ 1536 * B * M * eps^2 := by
  let E := shellStrips (1-|eps| * B) (1+|eps| * B) q (6*M*|eps|)
  have heB : 0 ≤ |eps| * B := mul_nonneg (abs_nonneg eps) hB.le
  have hEbound : volume E ≤ ENNReal.ofReal (768*B*M*eps^2) := by
    have h := volume_shellStrips_le (1-|eps| * B) (1+|eps| * B)
      (by linarith) (by linarith) q hq (6*M*|eps|) (by positivity)
    have heq : 64*(6*M*|eps|)*((1+|eps| * B)-(1-|eps| * B)) = 768*B*M*eps^2 := by
      calc
        64*(6*M*|eps|)*((1+|eps| * B)-(1-|eps| * B)) =
            768*B*M*(|eps|^2) := by ring
        _ = 768*B*M*eps^2 := by rw [sq_abs]
    simpa only [E, heq] using h
  have hEf : volume E ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hEbound ENNReal.ofReal_lt_top)
  have hEr : volume.real E ≤ 768*B*M*eps^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEbound
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 768*B*M*eps^2)] using h
  have hAf : volume (radialSet tau eps) ≠ ⊤ := by
    exact ne_of_lt ((measure_mono (radialSet_subset_ball_two tau eps B hB hsmall hbound)).trans_lt
      (isCompact_closedBall (0 : E4) 2).measure_lt_top)
  have hBf : volume (Metric.closedBall (0 : E4) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E4) 1).measure_lt_top.ne
  have h := walsh_quadrilateral_le (radialSet tau eps) (Metric.closedBall (0 : E4) 1) E
    (measurableSet_radialSet tau eps) measurableSet_closedBall
    (measurableSet_shellStrips _ _ _ _) hAf hBf hEf c ⟨q, fun _ => 0⟩ I
    (changed_character_mem_shellStrips tau eps B M hB hM hsmall hbound c q hoff hnormal I)
  have hfinal := h.trans (mul_le_mul_of_nonneg_left hEr (by norm_num : (0 : Real) ≤ 2))
  have hcalc : 2 * (768 * B * M * eps^2) = 1536 * B * M * eps^2 := by ring
  rw [hcalc] at hfinal
  exact hfinal
end SoberonConvexBody.ShellBounds
