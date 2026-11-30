-- Prove2me | solution 1 for P2M_BN_config__eq_schur_f937c5bdf52f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:34:52.215366+00:00
-- url     : https://prove2.me/submissions/7fad20b7-761c-4af5-93f5-41ec06882f09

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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) :
    configσ s - s ⬝ᵥ (diagonal fun i => s i * configD t ρ x i)⁻¹ *ᵥ s =
      configγ s t ρ x := by
  have hA :
      (diagonal fun i : Fin k => s i * configD t ρ x i) *
        (diagonal fun i => (s i * configD t ρ x i)⁻¹) = 1 := by
    ext i j
    simp only [mul_apply, diagonal_apply, one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_eq_single i]
      · simp only [↓reduceIte]
        have hd : s i * configD t ρ x i ≠ 0 :=
          mul_ne_zero (hs i).ne' (configD_pos t hρ x i).ne'
        field_simp [hd]
        exact div_self hd
      · intro k hk
        simp [hk]
    · simp only [hij, ↓reduceIte]
      refine Fintype.sum_eq_zero _ fun k => ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  rw [Matrix.inv_eq_right_inv hA]
  simp only [dotProduct, mulVec_diagonal, configγ, configQ, configσ]
  refine congrArg (fun z => configσ s - z) ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  have hd : s i * configD t ρ x i ≠ 0 :=
    mul_ne_zero (hs i).ne' (configD_pos t hρ x i).ne'
  field_simp [hd]
end BN
