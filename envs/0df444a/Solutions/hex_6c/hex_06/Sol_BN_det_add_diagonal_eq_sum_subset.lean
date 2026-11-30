-- Prove2me | solution 1 for BN.det_add_diagonal_eq_sum_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:31:00.73743+00:00
-- url     : https://prove2.me/submissions/ed7777ec-a840-498f-af34-4c066b77da90

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_19.hex_91.Thm_BN_det_submatrix_finset_eq
import Theorems.hex_28.hex_a4.Thm_BN_det_add_diagonal_eq_sum
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : n → ℝ) (I : Finset n)
    (hd : ∀ i, i ∉ I → d i = 0) :
    (A + diagonal d).det =
      ∑ S ∈ I.powerset,
        (∏ i ∈ S, d i) *
          (A.submatrix (Subtype.val : {x // x ∈ Sᶜ} → n)
            (Subtype.val : {x // x ∈ Sᶜ} → n)).det := by
  rw [det_add_diagonal_eq_sum]
  let e : Finset n ≃ Finset n :=
    { toFun := fun S ↦ (Sᶜ : Finset n)
      invFun := fun S ↦ Sᶜ
      left_inv := compl_compl
      right_inv := compl_compl }
  rw [Fintype.sum_equiv e
    (fun S ↦ (∏ i ∈ Sᶜ, d i) *
      (A.submatrix (Subtype.val : {x // x ∈ S} → n) Subtype.val).det)
    (fun S ↦ (∏ i ∈ S, d i) *
      (A.submatrix (Subtype.val : {x // x ∈ Sᶜ} → n) Subtype.val).det)
    (fun S ↦ by
      change (∏ i ∈ Sᶜ, d i) *
          (A.submatrix (Subtype.val : {x // x ∈ S} → n) Subtype.val).det =
        (∏ i ∈ Sᶜ, d i) *
          (A.submatrix (Subtype.val : {x // x ∈ (Sᶜ)ᶜ} → n) Subtype.val).det
      exact congrArg _ (det_submatrix_finset_eq A (compl_compl S).symm))]
  have hpow : I.powerset = univ.filter (fun S : Finset n ↦ S ⊆ I) := by
    ext S
    simp [mem_powerset]
  rw [hpow, sum_filter]
  refine Fintype.sum_congr _ _ fun S ↦ ?_
  by_cases hS : S ⊆ I
  · simp [hS]
  · have hz : ∏ i ∈ S, d i = 0 := by
      obtain ⟨i, hiS, hiI⟩ := not_subset.mp hS
      exact prod_eq_zero hiS (hd i hiI)
    simp [hS, hz]
end BN
