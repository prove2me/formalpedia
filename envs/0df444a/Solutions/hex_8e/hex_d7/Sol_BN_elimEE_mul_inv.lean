-- Prove2me | solution 1 for BN.elimEE_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:00:08.680529+00:00
-- url     : https://prove2.me/submissions/6713d9e4-a845-41d9-aad9-919cbec920bb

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
import Theorems.hex_52.hex_01.Thm_BN_MX_zBlock_posDef
import Theorems.hex_ff.hex_47.Thm_BN_elimEE_none_none
import Theorems.hex_14.hex_b8.Thm_BN_elimEE_none_some
import Theorems.hex_dd.hex_3d.Thm_BN_elimEE_some_none
import Theorems.hex_ca.hex_61.Thm_BN_elimEE_some_some
import Theorems.hex_95.hex_77.Thm_BN_mul_inv_of_isUnit_real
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
    elimEE s t ρ x * elimEEInv s t ρ x = 1 := by
  have h00 := (MX_z0_z0_pos s t ρ x hs hx).ne'
  have hZ := (MX_zBlock_posDef s t ρ x hs ht hρ).isUnit
  have hZmul :=
    mul_inv_of_isUnit_real hZ
  ext a b
  cases a with
  | none =>
    cases b with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, elimEE_none_none, elimEE_none_some,
        elimEEInv]
      exact mul_inv_cancel₀ h00
    | some h =>
      simp [Matrix.mul_apply, Fintype.sum_option, elimEE_none_none, elimEE_none_some,
        elimEEInv]
  | some i =>
    cases b with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, elimEE_some_none, elimEE_some_some,
        elimEEInv]
    | some h =>
      have h1 :
          ∑ i' : Fin k,
              elimEE s t ρ x (some i) (some i') *
                elimEEInv s t ρ x (some i') (some h) =
            (1 : Matrix (Fin k) (Fin k) ℝ) i h := by
        simpa [elimEE_some_some, elimEEInv, Matrix.mul_apply] using
          congrFun (congrFun hZmul i) h
      simpa [Matrix.mul_apply, Fintype.sum_option, elimEE_some_none, elimEEInv,
        Matrix.one_apply] using h1
end BN
