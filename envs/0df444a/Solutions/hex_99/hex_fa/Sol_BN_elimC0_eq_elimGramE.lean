-- Prove2me | solution 1 for BN.elimC0_eq_elimGramE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:38:13.913396+00:00
-- url     : https://prove2.me/submissions/33f9205f-953b-492f-aa67-80f46787b1f5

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
import Theorems.hex_3f.hex_19.Thm_BN_elimGramE_eq_z0_add_Z
import Theorems.hex_54.hex_a5.Thm_BN_elimC0_eq_sum_scaled
import Theorems.hex_a3.hex_f8.Thm_BN_elimGramZLead_full
import Theorems.hex_7d.hex_25.Thm_BN_MX_z0_z0_pos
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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    elimC0 s t ρ x = elimGramE s t ρ x := by
  ext α β
  have h00 := (MX_z0_z0_pos s t ρ x hs hx).ne'
  rw [elimC0_eq_sum_scaled s t ρ x hs ht hρ hx,
    elimGramE_eq_z0_add_Z s t ρ x hs ht hρ hx, elimGramZLead_full s t ρ x hs ht hρ]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    mul_left_comm, inv_mul_cancel₀ h00]
end BN
