-- Prove2me | solution 1 for BN.isCompletelyPositive_vecMulVec_add_smul_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:47:11.938431+00:00
-- url     : https://prove2.me/submissions/9cf067b5-015e-4162-b362-a67b88c803b9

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
import Theorems.hex_f2.hex_27.Thm_BN_pairLeft_nonneg
import Theorems.hex_ec.hex_f7.Thm_BN_pairRight_nonneg
import Theorems.hex_50.hex_27.Thm_BN_rankOne_pair_identity
import Theorems.hex_68.hex_b3.Thm_BN_interpolate_pair
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_06.hex_0a.Thm_BN_isCompletelyPositive_vecMulVec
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
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution {p : n → ℝ} (hp : 0 ≤ p)
    {i j : n} (hij : i ≠ j) {h : ℝ} (h0 : 0 ≤ h) (hle : h ≤ p i * p j) :
    IsCompletelyPositive
      (vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j)) := by
  set a := p i
  set b := p j
  by_cases hab0 : a * b = 0
  · have hh : h = 0 := le_antisymm (hle.trans_eq hab0) h0
    simpa [hh] using isCompletelyPositive_vecMulVec hp
  · have habpos : 0 < a * b :=
      lt_of_le_of_ne (mul_nonneg (hp i) (hp j)) (Ne.symm hab0)
    have ha : 0 < a := pos_of_mul_pos_left habpos (hp j)
    have hb : 0 < b := pos_of_mul_pos_right habpos (hp i)
    have habs : 0 < a + b := add_pos ha hb
    set t := h / (a * b)
    have ht0 : 0 ≤ t := div_nonneg h0 habpos.le
    have ht1 : t ≤ 1 := (div_le_one habpos).mpr hle
    have hth : t * (a * b) = h := div_mul_cancel₀ h hab0
    have hCP :
        IsCompletelyPositive
          (vecMulVec p p + (a * b) • vecMulVec (e i - e j) (e i - e j)) := by
      rw [rankOne_pair_identity hij habs]
      refine ((isCompletelyPositive_vecMulVec (pairLeft_nonneg hp i j)).smul ?_).add
        ((isCompletelyPositive_vecMulVec (pairRight_nonneg hp i j)).smul ?_)
      · exact div_nonneg ha.le habs.le
      · exact div_nonneg hb.le habs.le
    have hleft : IsCompletelyPositive ((1 - t) • vecMulVec p p) :=
      (isCompletelyPositive_vecMulVec hp).smul (sub_nonneg.mpr ht1)
    have := hleft.add (hCP.smul ht0)
    convert this using 1
    exact (interpolate_pair (p := p) (i := i) (j := j) (h := h) (t := t) hth).symm
end BN
