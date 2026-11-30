-- Prove2me | solution 1 for BN.M_eq_configF_mul_transpose_add_configL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:14.203132+00:00
-- url     : https://prove2.me/submissions/6d0f12ab-3011-4480-ae40-7988254afec1

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_f5.hex_88.Thm_BN_configF_mul_transpose_apply
import Theorems.hex_82.hex_dc.Thm_BN_configIdx_cases
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_85.hex_7c.Thm_BN_configL_z0_z0
import Theorems.hex_c6.hex_25.Thm_BN_configL_z0_z
import Theorems.hex_c2.hex_2d.Thm_BN_configL_z0_y
import Theorems.hex_88.hex_83.Thm_BN_configL_z_z
import Theorems.hex_5c.hex_f7.Thm_BN_configL_z_y
import Theorems.hex_5c.hex_e6.Thm_BN_configL_y_y
import Theorems.hex_2d.hex_7f.Thm_BN_configL_symm
import Theorems.hex_2e.hex_1f.Thm_BN_M_Xconfig_symm
import Theorems.hex_cd.hex_50.Thm_BN_FF_z0_z0
import Theorems.hex_22.hex_1f.Thm_BN_FF_z0_z
import Theorems.hex_e2.hex_9e.Thm_BN_FF_z0_y
import Theorems.hex_8c.hex_a9.Thm_BN_FF_z_z
import Theorems.hex_89.hex_db.Thm_BN_FF_z_y
import Theorems.hex_b0.hex_32.Thm_BN_FF_y_y
import Theorems.hex_35.hex_f8.Thm_BN_truncSq_neg_id
import Theorems.hex_57.hex_26.Thm_BN_MX_y_y_of_ne
import Theorems.hex_f6.hex_a3.Thm_BN_MX_y_y_diag
import Theorems.hex_2c.hex_ac.Thm_BN_MX_z0_y
import Theorems.hex_05.hex_de.Thm_BN_MX_z0_z
import Theorems.hex_89.hex_1b.Thm_BN_MX_z0_z0
import Theorems.hex_45.hex_76.Thm_BN_MX_z_y
import Theorems.hex_1b.hex_7d.Thm_BN_MX_z_z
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


attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      configF s t ρ x * (configF s t ρ x)ᵀ + configL s t ρ x := by
  ext α β
  refine configIdx_cases (p := p)
    (P := fun α =>
      M (Xconfig s t ρ x) α β =
        (configF s t ρ x * (configF s t ρ x)ᵀ) α β + configL s t ρ x α β) α ?_ ?_ ?_
  · refine configIdx_cases (p := p)
      (P := fun β =>
        M (Xconfig s t ρ x) idxZ0 β =
          (configF s t ρ x * (configF s t ρ x)ᵀ) idxZ0 β +
            configL s t ρ x idxZ0 β) β ?_ ?_ ?_
    · rw [MX_z0_z0 s t ρ x hs hx, FF_z0_z0, configL_z0_z0]
    · intro i
      rw [MX_z0_z, FF_z0_z, configL_z0_z]; ring
    · intro j
      rw [MX_z0_y s t ρ x hρ hx, FF_z0_y, configL_z0_y]; ring
  · intro i
    refine configIdx_cases (p := p)
      (P := fun β =>
        M (Xconfig s t ρ x) (idxZ i) β =
          (configF s t ρ x * (configF s t ρ x)ᵀ) (idxZ i) β +
            configL s t ρ x (idxZ i) β) β ?_ ?_ ?_
    · rw [M_Xconfig_symm, configF_mul_transpose_apply, dotProduct_comm,
        ← configF_mul_transpose_apply, configL_symm, MX_z0_z, FF_z0_z,
        configL_z0_z]; ring
    · intro h
      rw [MX_z_z s t ρ x hs ht hρ, FF_z_z, configL_z_z]
    · intro j
      rw [MX_z_y s t ρ x hs hρ, FF_z_y, configL_z_y, truncSq_neg_id]; ring
  · intro j
    refine configIdx_cases (p := p)
      (P := fun β =>
        M (Xconfig s t ρ x) (idxY j) β =
          (configF s t ρ x * (configF s t ρ x)ᵀ) (idxY j) β +
            configL s t ρ x (idxY j) β) β ?_ ?_ ?_
    · rw [M_Xconfig_symm, configF_mul_transpose_apply, dotProduct_comm,
        ← configF_mul_transpose_apply, configL_symm, MX_z0_y s t ρ x hρ hx,
        FF_z0_y, configL_z0_y]
      ring
    · intro i
      rw [M_Xconfig_symm, configF_mul_transpose_apply, dotProduct_comm,
        ← configF_mul_transpose_apply, configL_symm, MX_z_y s t ρ x hs hρ,
        FF_z_y, configL_z_y, truncSq_neg_id]
      ring
    · intro ℓ
      rcases eq_or_ne j ℓ with rfl | hjl
      · rw [MX_y_y_diag s t ρ x hs ht hρ hx, FF_y_y, configL_y_y]
        simp
      · rw [MX_y_y_of_ne s t ρ x hρ hx hjl, FF_y_y, configL_y_y, if_neg hjl]
        ring
end BN
