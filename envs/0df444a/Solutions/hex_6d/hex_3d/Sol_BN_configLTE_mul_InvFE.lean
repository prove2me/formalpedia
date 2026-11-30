-- Prove2me | solution 1 for BN.configLTE_mul_InvFE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:27:33.309163+00:00
-- url     : https://prove2.me/submissions/6db7b4dd-3919-44ba-8a50-4a399af094ab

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
import Theorems.hex_e9.hex_79.Thm_BN_configLTE_none
import Theorems.hex_03.hex_3b.Thm_BN_configLTE_some
import Theorems.hex_fd.hex_2b.Thm_BN_configInvFE_some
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) (j : Fin p) :
    (configLTE s t ρ x * configInvFE s t ρ x) j =
      -ρ j •
        (∑ i, (configQ s t ρ x i * truncSq (t i) (x j)) • v (t i) +
          (h t (configQ s t ρ x) (x j) / configγ s t ρ x) •
            Vvec t (configQ s t ρ x)) := by
  ext c
  simp only [mul_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  rw [Fintype.sum_option]
  simp only [configLTE_none, configLTE_some, configInvFE_some s t ρ x hs hρ hγ,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add]
  have hsum :
      ∑ i, -(s i * ρ j * truncSq (t i) (x j)) *
          ((configD t ρ x i)⁻¹ *
            (v (t i) c + (configγ s t ρ x)⁻¹ * Vvec t (configQ s t ρ x) c)) =
        -ρ j *
          (∑ i, configQ s t ρ x i * truncSq (t i) (x j) * v (t i) c +
            (h t (configQ s t ρ x) (x j) / configγ s t ρ x) *
              Vvec t (configQ s t ρ x) c) := by
    simp only [h, configQ, div_eq_mul_inv, mul_add, sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, neg_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Fintype.sum_congr _ _ fun i => ?_
      ring
    · simp [mul_assoc, mul_left_comm, mul_comm]
  rw [hsum]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add]
end BN
