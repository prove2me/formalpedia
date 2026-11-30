-- Prove2me | solution 1 for BN.one_sub_transpose_mul_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:23.465282+00:00
-- url     : https://prove2.me/submissions/f60fdc19-0e76-4dbf-892d-3b81fa350011

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_25.hex_b4.Thm_BN_woodbury_add_mul_transpose
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (L : Matrix ι ι R) (F : Matrix ι κ R)
    (hL : IsUnit L) (hW : IsUnit (1 + Fᵀ * L⁻¹ * F)) :
    (1 : Matrix κ κ R) - Fᵀ * (L + F * Fᵀ)⁻¹ * F = (1 + Fᵀ * L⁻¹ * F)⁻¹ := by
  rw [woodbury_add_mul_transpose L F hL hW]
  set S := Fᵀ * L⁻¹ * F
  set W := (1 : Matrix κ κ R) + S
  have hsub :
      Fᵀ * (L⁻¹ - L⁻¹ * F * W⁻¹ * Fᵀ * L⁻¹) * F = S - S * W⁻¹ * S := by
    simp only [S, W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hsub]
  have hrearr : (1 : Matrix κ κ R) - (S - S * W⁻¹ * S) = 1 - S + S * W⁻¹ * S := by
    abel
  rw [hrearr]
  have hWr : W⁻¹ * W = 1 := by
    simpa [W, S] using nonsing_inv_mul W ((isUnit_iff_isUnit_det _).1 hW)
  have hWS : S * (1 + S) = W * S := by
    simp [W, Matrix.mul_add, Matrix.add_mul]
  have h1S : (1 - S) * (1 + S) = 1 - S * S := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have hright : (1 - S + S * W⁻¹ * S) * W = 1 := by
    calc
      (1 - S + S * W⁻¹ * S) * W
          = (1 - S) * W + S * W⁻¹ * S * W := by rw [add_mul]
      _ = (1 - S) * (1 + S) + S * W⁻¹ * (S * (1 + S)) := by
            simp [W, Matrix.mul_assoc]
      _ = 1 - S * S + S * W⁻¹ * (W * S) := by rw [h1S, hWS]
      _ = 1 - S * S + S * (W⁻¹ * W) * S := by simp [Matrix.mul_assoc]
      _ = 1 - S * S + S * S := by rw [hWr, Matrix.mul_one]
      _ = 1 := by abel
  exact (inv_eq_left_inv hright).symm
end BN
