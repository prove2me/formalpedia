-- Prove2me | solution 1 for BN.isSymm_mulVec_one_eq_weightedLaplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:12:04.932545+00:00
-- url     : https://prove2.me/submissions/067866a4-a422-4376-b7a8-f9c1b0710112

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
import Theorems.hex_a5.hex_a3.Thm_BN_weighted_sum_offDiag
import Theorems.hex_c8.hex_8c.Thm_BN_weighted_sum_diag
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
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
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) (h1 : A *ᵥ (1 : n → ℝ) = 0) :
    A = ∑ p, ∑ q,
      (if p < q then -(A p q) else 0) • vecMulVec (e p - e q) (e p - e q) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with hij | hij
  · subst hij
    rw [weighted_sum_diag (fun p q => -(A p q)) i]
    have hrow : ∑ c, A i c = 0 := by
      simpa [mulVec, dotProduct, mul_one] using congrArg (fun f => f i) h1
    have hsplit :
        ∑ c, (if c = i then (0 : ℝ) else A i c) =
          ∑ c, (if i < c then A i c else 0) +
            ∑ c, (if c < i then A i c else 0) := by
      have hc (c : n) :
          (if c = i then (0 : ℝ) else A i c) =
            (if i < c then A i c else 0) + (if c < i then A i c else 0) := by
        rcases lt_trichotomy c i with hlt | heq | hgt
        · simp [ne_of_lt hlt, hlt, not_lt.mpr hlt.le]
        · subst heq; simp
        · simp [ne_of_gt hgt, hgt, not_lt.mpr hgt.le]
      simp_rw [hc, sum_add_distrib]
    have hzero : A i i + ∑ c, (if c = i then 0 else A i c) = 0 := by
      have herase :
          ∑ c, (if c = i then (0 : ℝ) else A i c) =
            ∑ c ∈ Finset.univ.erase i, A i c := by
        rw [Finset.sum_ite]
        simp [Finset.filter_eq', Finset.filter_ne']
      have hsum :
          ∑ c, A i c = A i i + ∑ c ∈ Finset.univ.erase i, A i c := by
        rw [← Finset.sum_erase_add (s := Finset.univ) (a := i)]
        · abel
        · exact Finset.mem_univ i
      rw [herase, ← hsum, hrow]
    rw [hsplit] at hzero
    have hsymsum :
        ∑ p, (if p < i then -(A p i) else 0) =
          ∑ p, (if p < i then -(A i p) else 0) := by
      refine Fintype.sum_congr _ _ fun p => ?_
      simp [hA.apply i p]
    have hneg :
        ∑ q, (if i < q then -(A i q) else 0) +
            ∑ p, (if p < i then -(A i p) else 0) =
          -((∑ c, if i < c then A i c else 0) +
              ∑ c, if c < i then A i c else 0) := by
      have hnegite (P : n → Prop) [DecidablePred P] :
          ∑ c, (if P c then -(A i c) else (0 : ℝ)) =
            -∑ c, (if P c then A i c else 0) := by
        have : ∑ c, (if P c then -(A i c) else (0 : ℝ)) =
            ∑ c, -(if P c then A i c else 0) := by
          refine Fintype.sum_congr _ _ fun c => ?_
          split_ifs <;> ring
        rw [this, Finset.sum_neg_distrib]
      rw [hnegite (fun c => i < c), hnegite (fun c => c < i), neg_add]
    rw [hsymsum, hneg]
    linarith
  · rw [weighted_sum_offDiag (fun p q => -(A p q)) hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt]
    · simp [hgt, not_lt.mpr hgt.le]
      exact (hA.apply i j).symm
end BN
