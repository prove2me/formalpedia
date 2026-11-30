-- Prove2me | solution 1 for BN.configLred_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:24:57.25256+00:00
-- url     : https://prove2.me/submissions/b431b3bd-7c39-47d4-9296-2dbcf9fea803

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_c6.hex_f7.Thm_BN_configLEE_inv
import Theorems.hex_e9.hex_79.Thm_BN_configLTE_none
import Theorems.hex_03.hex_3b.Thm_BN_configLTE_some
import Theorems.hex_b7.hex_8b.Thm_BN_configLET_none
import Theorems.hex_cb.hex_07.Thm_BN_configLET_some
import Theorems.hex_1f.hex_fe.Thm_BN_configLTT_apply
import Theorems.hex_70.hex_91.Thm_BN_mul_vecMulVec_mul_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) {j ℓ : Fin p} (hjl : j ≠ ℓ) :
    -(configLred s t ρ x hs hρ hγ j ℓ) =
      ρ j * ρ ℓ *
        (∑ i, configQ s t ρ x i * truncSq (t i) (x j) * truncSq (t i) (x ℓ) +
          h t (configQ s t ρ x) (x j) * h t (configQ s t ρ x) (x ℓ) /
            configγ s t ρ x) := by
  have hLTT : configLTT s t ρ x j ℓ = 0 := by
    simp [configLTT_apply, hjl]
  have hsplit :
      configLTE s t ρ x *
          (configLEE_invDiag s t ρ x +
            (configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x)) *
          configLET s t ρ x =
        configLTE s t ρ x * configLEE_invDiag s t ρ x * configLET s t ρ x +
          configLTE s t ρ x *
            ((configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x)) *
            configLET s t ρ x := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hD :
      (configLTE s t ρ x * configLEE_invDiag s t ρ x * configLET s t ρ x) j ℓ =
        ρ j * ρ ℓ *
          ∑ i, configQ s t ρ x i * truncSq (t i) (x j) * truncSq (t i) (x ℓ) := by
    have hinner (a : Option (Fin k)) :
        ∑ b, configLTE s t ρ x j b * configLEE_invDiag s t ρ x b a =
          configLTE s t ρ x j a * configLEE_invDiag s t ρ x a a := by
      rw [Fintype.sum_eq_single a]
      · intro b hb
        simp only [configLEE_invDiag]
        rw [diagonal_apply_ne _ hb, mul_zero]
    simp only [mul_apply]
    have : ∑ a, (∑ b, configLTE s t ρ x j b * configLEE_invDiag s t ρ x b a) *
        configLET s t ρ x a ℓ =
        ∑ a, configLTE s t ρ x j a * configLEE_invDiag s t ρ x a a *
          configLET s t ρ x a ℓ := by
      refine Fintype.sum_congr _ _ fun a => ?_
      rw [hinner]
    rw [this, Fintype.sum_option]
    simp only [configLTE_none, configLET_none, configLEE_invDiag, diagonal_apply,
      zero_mul, mul_zero, zero_add]
    simp only [configLTE_some, configLET_some, configQ, div_eq_mul_inv,
      configLEE_invDiag, diagonal_apply_eq, ↓reduceIte]
    have hterm (i : Fin k) :
        -(s i * ρ j * truncSq (t i) (x j)) * (s i * configD t ρ x i)⁻¹ *
            -(s i * ρ ℓ * truncSq (t i) (x ℓ)) =
          ρ j * ρ ℓ *
            (s i * (configD t ρ x i)⁻¹ * truncSq (t i) (x j) * truncSq (t i) (x ℓ)) := by
      have hd : configD t ρ x i ≠ 0 := (configD_pos t hρ x i).ne'
      have hsi : s i ≠ 0 := (hs i).ne'
      field_simp [hd, hsi]
    simp_rw [hterm]
    simp [mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
  have hW :
      (configLTE s t ρ x *
          ((configγ s t ρ x)⁻¹ •
            vecMulVec (configW t ρ x) (configW t ρ x)) *
          configLET s t ρ x) j ℓ =
        ρ j * ρ ℓ * (h t (configQ s t ρ x) (x j) *
          h t (configQ s t ρ x) (x ℓ) / configγ s t ρ x) := by
    have hdot (jj : Fin p) :
        ∑ a, configLTE s t ρ x jj a * configW t ρ x a =
          -ρ jj * h t (configQ s t ρ x) (x jj) := by
      rw [Fintype.sum_option]
      simp only [configLTE_none, configLTE_some, configW, h, configQ,
        div_eq_mul_inv, zero_mul, zero_add]
      simp [mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
    have hLETdot :
        ∑ b, configW t ρ x b * configLET s t ρ x b ℓ =
          -ρ ℓ * h t (configQ s t ρ x) (x ℓ) := by
      rw [Fintype.sum_option]
      simp only [configLET_none, configLET_some, configW, h, configQ,
        div_eq_mul_inv, zero_mul, zero_add]
      simp [mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
    have hfactor :
        (configLTE s t ρ x *
            ((configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x)) *
            configLET s t ρ x) j ℓ =
          (configγ s t ρ x)⁻¹ *
            (∑ a, configLTE s t ρ x j a * configW t ρ x a) *
              (∑ b, configW t ρ x b * configLET s t ρ x b ℓ) := by
      have hsmul :
          configLTE s t ρ x *
              ((configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x)) *
              configLET s t ρ x =
            (configγ s t ρ x)⁻¹ •
              (configLTE s t ρ x * vecMulVec (configW t ρ x) (configW t ρ x) *
                configLET s t ρ x) := by
        simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, Matrix.smul_apply, smul_eq_mul, mul_vecMulVec_mul_apply]
      ring
    rw [hfactor, hdot, hLETdot]
    ring
  simp only [configLred, Matrix.sub_apply, hLTT, zero_sub, neg_neg]
  rw [configLEE_inv s t ρ x hs hρ hγ, hsplit, Matrix.add_apply, hD, hW]
  ring
end BN
