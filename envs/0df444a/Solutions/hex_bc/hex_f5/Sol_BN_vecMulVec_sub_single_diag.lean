-- Prove2me | solution 1 for BN.vecMulVec_sub_single_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:41:54.544333+00:00
-- url     : https://prove2.me/submissions/a8fa018f-e6bc-4cbe-9fa3-f344e127fd14

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_46.hex_28.Thm_BN_vecMulVec_sub_single_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution {n : Type*} [DecidableEq n] (u v a : n) :
    vecMulVec (e u - e v) (e u - e v) a a =
      if u = v then (0 : ℝ) else if a = u ∨ a = v then 1 else 0 := by
  rcases eq_or_ne u v with huv | huv
  · subst huv
    simp [vecMulVec_apply]
  · rw [vecMulVec_sub_single_apply huv]
    have : ¬ (a = u ∧ a = v) := fun h => huv (h.1.symm.trans h.2)
    split_ifs <;> simp_all
end BN
