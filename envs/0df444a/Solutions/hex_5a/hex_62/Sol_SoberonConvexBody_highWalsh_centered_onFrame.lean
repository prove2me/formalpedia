-- Prove2me | solution 1 for SoberonConvexBody.highWalsh_centered_onFrame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:01:35.107363+00:00
-- url     : https://prove2.me/submissions/11b88600-3547-4105-b80c-fe825af8d391

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_47.hex_eb.Thm_SoberonConvexBody_radial_integral_formula
import Theorems.hex_52.hex_d1.Thm_SoberonConvexBody_Cells_centered_signCharacter_pos_smul
import Theorems.hex_05.hex_e7.Thm_SoberonConvexBody_Cells_measurable_signCharacter
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_bd.hex_1e.Thm_SoberonConvexBody_SphereGeometry_integrable_centered_character_mul_polynomial
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_b6.hex_70.Thm_SoberonConvexBody_SphereGeometry_integral_centered_character
import Theorems.hex_cc.hex_0c.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high012
import Theorems.hex_0c.hex_8a.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high0123
import Theorems.hex_63.hex_a1.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high013
import Theorems.hex_12.hex_71.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high023
import Theorems.hex_1b.hex_6f.Thm_SoberonConvexBody_SphereGeometry_integral_centered_polynomial_high123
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
section
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
private theorem centered_radial_walsh
    (tau eps : Real) (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (I : Walsh4.Index) (hI : I.Nonempty)
    (hpos : forall u : E4, norm u = 1 ->
      0 <= 1 + eps * angularPerturbation tau u) :
    walsh (radialMeasure tau eps) ⟨ q, fun _ => 0 ⟩ I =
      (eps / 4) * ∫ u : SphereGeometry.UnitSphere,
        Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : E4) *
          Tensors.tensorPolynomial tau (u : E4) ∂ SphereGeometry.sphereVolume := by
  let c : HyperplaneCfg := ⟨ q, fun _ => 0 ⟩
  let g : SphereGeometry.UnitSphere -> Real :=
    fun u => Cells.signCharacter c I (u : E4)
  let f : SphereGeometry.UnitSphere -> Real :=
    fun u => Tensors.tensorPolynomial tau (u : E4)
  have hg : Measurable (Cells.signCharacter c I) := Cells.measurable_signCharacter c I
  have hang : forall r : Real, 0 < r -> forall u : E4, norm u = 1 ->
      Cells.signCharacter c I (r • u) = Cells.signCharacter c I u := by
    intro r hr u _
    exact Cells.centered_signCharacter_pos_smul q I r hr u
  have hpolar : walsh (radialMeasure tau eps) c I =
      (1 / 4 : Real) * ∫ u : SphereGeometry.UnitSphere,
        g u * (1 + eps * f u) ∂ SphereGeometry.sphereVolume := by
    simpa only [walsh, radialMeasure, g, f, SphereGeometry.sphereVolume,
      Tensors.tensorPolynomial, angularPerturbation] using
        radial_integral_formula tau eps (Cells.signCharacter c I) hg hang hpos
  have hIg : Integrable g SphereGeometry.sphereVolume := by
    simpa only [mul_one] using
      SphereGeometry.integrable_sign_mul_continuous g (fun _ => (1 : Real))
        (hg.comp measurable_subtype_coe)
        (fun u => Walsh4.abs_char I (Cells.pattern c (u : E4))) continuous_const
  have hIgp : Integrable (fun u => g u * f u) SphereGeometry.sphereVolume :=
    SphereGeometry.integrable_centered_character_mul_polynomial tau q I
  have hzero : (∫ u, g u ∂ SphereGeometry.sphereVolume) = 0 :=
    SphereGeometry.integral_centered_character q hq I hI
  have hsplit :
      (∫ u, g u * (1 + eps * f u) ∂ SphereGeometry.sphereVolume) =
        (∫ u, g u ∂ SphereGeometry.sphereVolume) +
          eps * (∫ u, g u * f u ∂ SphereGeometry.sphereVolume) := by
    calc
      (∫ u, g u * (1 + eps * f u) ∂ SphereGeometry.sphereVolume) =
          ∫ u, g u + eps * (g u * f u) ∂ SphereGeometry.sphereVolume := by
        apply integral_congr_ae
        filter_upwards with u
        ring
      _ = (∫ u, g u ∂ SphereGeometry.sphereVolume) +
          eps * (∫ u, g u * f u ∂ SphereGeometry.sphereVolume) := by
        rw [integral_add hIg (hIgp.const_mul eps), integral_const_mul]
  rw [hpolar, hsplit, hzero]
  change (1 / 4 : Real) * (0 + eps * (∫ u, g u * f u
    ∂ SphereGeometry.sphereVolume)) =
      (eps / 4) * (∫ u, g u * f u ∂ SphereGeometry.sphereVolume)
  ring
end SoberonConvexBody
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau eps : Real) (q : Fin 4 -> E4)
    (hq : Tensors.IsONFrame q)
    (hpos : forall u : E4, norm u = 1 ->
      0 <= 1 + eps * angularPerturbation tau u) :
    highWalsh (radialMeasure tau eps)
      ⟨ q, fun _ => 0 ⟩ = eps • scaledObstruction tau q := by
  have h123 := centered_radial_walsh tau eps q hq {1,2,3} (by decide) hpos
  rw [SphereGeometry.integral_centered_polynomial_high123 tau q hq] at h123
  have h023 := centered_radial_walsh tau eps q hq {0,2,3} (by decide) hpos
  rw [SphereGeometry.integral_centered_polynomial_high023 tau q hq] at h023
  have h013 := centered_radial_walsh tau eps q hq {0,1,3} (by decide) hpos
  rw [SphereGeometry.integral_centered_polynomial_high013 tau q hq] at h013
  have h012 := centered_radial_walsh tau eps q hq {0,1,2} (by decide) hpos
  rw [SphereGeometry.integral_centered_polynomial_high012 tau q hq] at h012
  have h0123 := centered_radial_walsh tau eps q hq {0,1,2,3} (by decide) hpos
  rw [SphereGeometry.integral_centered_polynomial_high0123 tau q hq] at h0123
  ext i
  fin_cases i <;>
    simp [highWalsh, scaledObstruction, highScale, Tensors.obstruction,
      PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      h123, h023, h013, h012, h0123] <;> ring
end SoberonConvexBody
