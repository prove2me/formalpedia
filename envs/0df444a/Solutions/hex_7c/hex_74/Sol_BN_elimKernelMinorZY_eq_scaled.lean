-- Prove2me | solution 1 for BN.elimKernelMinorZY_eq_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:06:33.551023+00:00
-- url     : https://prove2.me/submissions/96432ae4-6c86-436c-8197-3785c5484990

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
import Theorems.hex_2d.hex_74.Thm_BN_one_add_mul_sq_eq_sq_mul_max_sub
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
theorem _root_.solution (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (xval : ℝ) {m : ℕ} (e : Fin m → Fin k) (jidx : Fin k) (a b : Fin m.succ) :
    elimKernelMinorZY t xval e jidx a b =
      (if a = Fin.last m then (1 : ℝ) else t (elimSnoc e jidx a) ^ 2) *
        truncatedSquare (elimRowArg t xval e jidx) (elimColArg t e jidx) a b := by
  by_cases ha : a = Fin.last m
  · subst ha
    simp [elimKernelMinorZY, elimKernelZY, elimRowArg, elimColArg, truncatedSquare]
  · simp only [elimKernelMinorZY, elimKernelZZ, elimRowArg, elimColArg, truncatedSquare,
      ha, ↓reduceIte, of_apply]
    simpa using one_add_mul_sq_eq_sq_mul_max_sub (ht _) (ht _)
end BN
