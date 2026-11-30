-- Prove2me | solution 1 for BN.snoc_eq_elim_comp_finSumFinEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:59:56.178253+00:00
-- url     : https://prove2.me/submissions/86abcca0-f713-456f-a88d-c31b296b2929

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
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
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
namespace BN
theorem _root_.solution (e : Fin r → ι) (x : ι) :
    Fin.snoc e x =
      Sum.elim e (fun _ : Fin 1 ↦ x) ∘ (finSumFinEquiv (m := r) (n := 1)).symm := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    have hlast : (finSumFinEquiv (m := r) (n := 1)).symm (Fin.last r) = Sum.inr 0 := by
      refine (finSumFinEquiv (m := r) (n := 1)).symm_apply_eq.2 ?_
      apply Fin.ext
      simp [finSumFinEquiv_apply_right]
    simp [Fin.snoc_last, hlast]
  | cast k =>
    simp [Fin.snoc_castSucc, finSumFinEquiv_symm_apply_castSucc]
end BN
