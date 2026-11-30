-- Prove2me | solution 1 for NewtonianLipschitz.newtonianJacobianMatrix_mulVec_norm_le_candidateMaximum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T04:05:26.288295+00:00
-- url     : https://prove2.me/submissions/27aaefde-db88-4198-990b-06b619c5b510

module
public import Definitions.hex_4d.hex_8a.Def_NewtonianLipschitz_JacobianCartesianBound
public import Definitions.hex_9e.hex_ff.Def_NewtonianLipschitz_JacobianOperatorAction
public import Theorems.hex_f7.hex_3b.Thm_NewtonianLipschitz_matrix3_mulVec_coordinate_abs_le_rowSum
public import Theorems.hex_c2.hex_4b.Thm_NewtonianLipschitz_candidateMaximum_nonneg
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_5c.hex_bc.Thm_NewtonianLipschitz_newtonianJacobianMatrix_rowSum_le_candidateMaximum_norm
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_4f.hex_82.Thm_NewtonianLipschitz_swapYZIndex_one
public import Theorems.hex_71.hex_77.Thm_NewtonianLipschitz_swapYZIndex_two
public import Theorems.hex_16.hex_79.Thm_NewtonianLipschitz_swapYZIndex_zero
public import Theorems.hex_0d.hex_cf.Thm_NewtonianLipschitz_swapYZVec_one
public import Theorems.hex_ef.hex_7b.Thm_NewtonianLipschitz_swapYZVec_two
public import Theorems.hex_64.hex_d5.Thm_NewtonianLipschitz_swapYZVec_zero
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.coordinateAbs_apply
attribute [local simp] NewtonianLipschitz.cycleIndex_one
attribute [local simp] NewtonianLipschitz.cycleIndex_two
attribute [local simp] NewtonianLipschitz.cycleIndex_zero
attribute [local simp] NewtonianLipschitz.cycleVec_one
attribute [local simp] NewtonianLipschitz.cycleVec_two
attribute [local simp] NewtonianLipschitz.cycleVec_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.swapYZIndex_one
attribute [local simp] NewtonianLipschitz.swapYZIndex_two
attribute [local simp] NewtonianLipschitz.swapYZIndex_zero
attribute [local simp] NewtonianLipschitz.swapYZVec_one
attribute [local simp] NewtonianLipschitz.swapYZVec_two
attribute [local simp] NewtonianLipschitz.swapYZVec_zero
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero



set_option autoImplicit true
@[expose] public section
public section
open Matrix
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution
    (μ : ℝ) (x h : Vec3)
    (hμ : 0 ≤ μ) (hx : x ≠ 0) :
    ‖newtonianJacobianMatrix μ x *ᵥ h‖ ≤
      ((1 / ‖x‖ ^ 3) * (μ * candidateMaximum)) * ‖h‖ := by
  have hfactor :
      0 ≤ (1 / ‖x‖ ^ 3) * (μ * candidateMaximum) :=
    mul_nonneg (by positivity)
      (mul_nonneg hμ candidateMaximum_nonneg)
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg hfactor (norm_nonneg h))).2
  intro i
  have hcoord :
      |(newtonianJacobianMatrix μ x *ᵥ h) i| ≤
        ((1 / ‖x‖ ^ 3) * (μ * candidateMaximum)) * ‖h‖ := by
    calc
      |(newtonianJacobianMatrix μ x *ᵥ h) i|
        ≤ (∑ j : Fin 3,
            |newtonianJacobianMatrix μ x i j|) * ‖h‖ :=
          matrix3_mulVec_coordinate_abs_le_rowSum
            (newtonianJacobianMatrix μ x) h i
      _ ≤ ((1 / ‖x‖ ^ 3) * (μ * candidateMaximum)) * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (newtonianJacobianMatrix_rowSum_le_candidateMaximum_norm
            μ x i hμ hx) (norm_nonneg h)
  simpa only [Real.norm_eq_abs] using hcoord
end NewtonianLipschitz
