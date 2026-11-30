-- Prove2me | solution 1 for BN.weighted_sum_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:08.15213+00:00
-- url     : https://prove2.me/submissions/ee8c7d82-fc51-48c3-bb1a-f8767f8a318c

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
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_ea.hex_a7.Thm_BN_sum_sum_ite_eq_pair
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_60.hex_25.Thm_BN_vecMulVec_sub_single_offDiag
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
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (ℓ : n → n → ℝ) {i j : n} (hij : i ≠ j) :
    ∑ p, ∑ q, (if p < q then ℓ p q else 0) *
        vecMulVec (e p - e q) (e p - e q) i j =
      if i < j then -ℓ i j else if j < i then -ℓ j i else 0 := by
  simp_rw [vecMulVec_sub_single_offDiag hij]
  have hdecomp (p q : n) :
      (if p < q then ℓ p q else 0) *
          (if p = i ∧ q = j then (-1 : ℝ) else if p = j ∧ q = i then -1 else 0) =
        (if p = i ∧ q = j then -(if i < j then ℓ i j else 0) else 0) +
          (if p = j ∧ q = i then -(if j < i then ℓ j i else 0) else 0) := by
    by_cases h1 : p = i ∧ q = j
    · simp [h1]
      exact fun h_eq _ => (hij h_eq).elim
    · by_cases h2 : p = j ∧ q = i
      · simp [h2]
        exact fun h_eq _ => (hij h_eq.symm).elim
      · simp [h1, h2]
  simp_rw [hdecomp, sum_add_distrib]
  rw [sum_sum_ite_eq_pair, sum_sum_ite_eq_pair]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · exact (hij heq).elim
  · simp [hgt, not_lt.mpr hgt.le]
end BN
