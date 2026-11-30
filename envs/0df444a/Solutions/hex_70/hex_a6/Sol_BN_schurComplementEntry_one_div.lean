-- Prove2me | solution 1 for BN.schurComplementEntry_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:37.964759+00:00
-- url     : https://prove2.me/submissions/3378ff28-3e8c-4ffb-a8e6-a861ddb6a5a2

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
import Theorems.hex_88.hex_86.Thm_BN_schurComplementEntry_one
import Theorems.hex_3d.hex_1c.Thm_BN_inv_fin_one_apply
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
theorem _root_.solution (A : Matrix ι ι ℝ) (q α j : ι) (hq : A q q ≠ 0) :
    schurComplementEntry A (fun _ : Fin 1 ↦ q) α j =
      A α j - A α q * A q j / A q q := by
  have hinv :
      (A.submatrix (fun _ : Fin 1 ↦ q) (fun _ : Fin 1 ↦ q))⁻¹ 0 0 = (A q q)⁻¹ := by
    have h0 : (A.submatrix (fun _ : Fin 1 ↦ q) (fun _ : Fin 1 ↦ q)) 0 0 ≠ 0 := by
      simpa [submatrix_apply] using hq
    rw [inv_fin_one_apply _ h0, submatrix_apply]
  rw [schurComplementEntry_one, hinv, div_eq_mul_inv]
  ring
end BN
