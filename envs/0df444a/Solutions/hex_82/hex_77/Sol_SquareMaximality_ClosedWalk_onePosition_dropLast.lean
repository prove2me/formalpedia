-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.onePosition_dropLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:39.335781+00:00
-- url     : https://prove2.me/submissions/1ef80d9f-3ba2-4357-8190-f879cdbdbe10

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_04.hex_e6.Thm_SquareMaximality_ClosedWalk_oneStepAt_dropLast
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (γ : OneWord (n + 1)) (ht : t ≤ n) :
    onePosition (dropLast γ) t = onePosition γ t := by
  simp only [onePosition]
  apply Finset.sum_congr rfl
  intro j hj
  exact oneStepAt_dropLast γ (by have := Finset.mem_range.mp hj; omega)
end SquareMaximality.ClosedWalk
