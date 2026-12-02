-- Prove2me | solution 1 for MarshallHall.wordValue_eq_freeGroup_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:17.796791+00:00
-- url     : https://prove2.me/submissions/2eb72a72-4929-4ae1-a33a-43dedf5cadd0

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
attribute [local simp] MarshallHall.rightMulEquiv_mk


attribute [local simp] MarshallHall.wordValue_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.actionStates_cons

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution (w : List (α × Bool)) :
    wordValue w = FreeGroup.mk w := by
  induction w with
  | nil => simp [wordValue, FreeGroup.one_eq_mk]
  | cons x w ih =>
      calc
        wordValue (x :: w) = signedLetter x * wordValue w := rfl
        _ = FreeGroup.mk [x] * FreeGroup.mk w := by
          rw [ih]
          congr 1
          cases x with
          | mk a b =>
              cases b <;> simp [signedLetter, FreeGroup.of, FreeGroup.invRev]
        _ = FreeGroup.mk ([x] ++ w) := FreeGroup.mul_mk
        _ = FreeGroup.mk (x :: w) := rfl
end MarshallHall
