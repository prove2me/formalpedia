-- Prove2me | solution 1 for BN.schurComplementEntry_eq_minor_div_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:16:27.111046+00:00
-- url     : https://prove2.me/submissions/b88cf632-c3cc-4f44-b801-abe51c9379ca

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
import Theorems.hex_61.hex_0d.Thm_BN_submatrix_elim_eq_fromBlocks
import Theorems.hex_f7.hex_f0.Thm_BN_det_submatrix_snoc_eq_det_elim
import Theorems.hex_d7.hex_1e.Thm_BN_mul_fin_one_apply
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
namespace BN
theorem _root_.solution (A : Matrix ι ι ℝ) (e : Fin r → ι)
    (_he : e.Injective) {α j : ι} (_hα : α ∉ Set.range e) (_hj : j ∉ Set.range e)
    (hdet : (A.submatrix e e).det ≠ 0) :
    schurComplementEntry A e α j =
      (A.submatrix (Fin.snoc e α) (Fin.snoc e j)).det / (A.submatrix e e).det := by
  let AII := A.submatrix e e
  let B : Matrix (Fin r) (Fin 1) ℝ := A.submatrix e fun _ ↦ j
  let C : Matrix (Fin 1) (Fin r) ℝ := A.submatrix (fun _ ↦ α) e
  let D : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix (fun _ ↦ α) fun _ ↦ j
  have hunit : IsUnit AII := (Matrix.isUnit_iff_isUnit_det AII).2 (Ne.isUnit hdet)
  letI : Invertible AII := hunit.invertible
  have hblocks : A.submatrix (Sum.elim e fun _ : Fin 1 ↦ α) (Sum.elim e fun _ : Fin 1 ↦ j) =
      fromBlocks AII B C D := submatrix_elim_eq_fromBlocks A e α j
  have hdetb : (fromBlocks AII B C D).det = AII.det * (D - C * ⅟AII * B).det :=
    det_fromBlocks₁₁ AII B C D
  have hsnoc : (A.submatrix (Fin.snoc e α) (Fin.snoc e j)).det = (fromBlocks AII B C D).det := by
    rw [det_submatrix_snoc_eq_det_elim, hblocks]
  have hentry : (D - C * ⅟AII * B).det = schurComplementEntry A e α j := by
    rw [det_fin_one, Matrix.sub_apply, invOf_eq_nonsing_inv, mul_fin_one_apply]
    simp [schurComplementEntry, AII, B, C, D, submatrix_apply]
  rw [eq_div_iff hdet, hsnoc, hdetb, hentry, mul_comm]
end BN
