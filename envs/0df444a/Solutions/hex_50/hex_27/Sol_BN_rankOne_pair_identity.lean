-- Prove2me | solution 1 for BN.rankOne_pair_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:39:34.681284+00:00
-- url     : https://prove2.me/submissions/32d942ac-3c7f-48aa-ad80-7a5be35409b3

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
import Theorems.hex_98.hex_71.Thm_BN_pairLeft_eq
import Theorems.hex_04.hex_4d.Thm_BN_pairRight_eq
import Theorems.hex_1b.hex_37.Thm_BN_vecMulVec_add_self
import Theorems.hex_cd.hex_91.Thm_BN_vecMulVec_sub_self
import Theorems.hex_2f.hex_be.Thm_BN_vecMulVec_smul_self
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
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution {p : n → ℝ} {i j : n} (hij : i ≠ j)
    (hab : 0 < p i + p j) :
    vecMulVec p p + (p i * p j) • vecMulVec (e i - e j) (e i - e j) =
      (p i / (p i + p j)) • vecMulVec (pairLeft p i j) (pairLeft p i j) +
        (p j / (p i + p j)) • vecMulVec (pairRight p i j) (pairRight p i j) := by
  set a := p i
  set b := p j
  set s := a + b
  set d := e i - e j
  have hs : s ≠ 0 := hab.ne'
  have hU : pairLeft p i j = p + b • d := pairLeft_eq p hij
  have hV : pairRight p i j = p - a • d := pairRight_eq p hij
  have hUU :
      vecMulVec (pairLeft p i j) (pairLeft p i j) =
        vecMulVec p p + b • (vecMulVec p d + vecMulVec d p) +
          (b * b) • vecMulVec d d := by
    rw [hU, vecMulVec_add_self, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul_self]
    rw [smul_add]
    abel
  have hVV :
      vecMulVec (pairRight p i j) (pairRight p i j) =
        vecMulVec p p - a • (vecMulVec p d + vecMulVec d p) +
          (a * a) • vecMulVec d d := by
    rw [hV, vecMulVec_sub_self, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul_self]
    rw [smul_add]
    abel
  ext x y
  have h1 := congr_fun (congr_fun hUU x) y
  have h2 := congr_fun (congr_fun hVV x) y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]
  field_simp [hs]
  ring
end BN
