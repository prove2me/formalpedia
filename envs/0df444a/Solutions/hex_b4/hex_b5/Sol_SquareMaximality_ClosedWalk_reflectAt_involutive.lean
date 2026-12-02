-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectAt_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:23:12.223837+00:00
-- url     : https://prove2.me/submissions/d6531b01-c8cd-4b02-b15c-86505c09ed22

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} :
    Function.Involutive (reflectAt σ : OneWord n → OneWord n) := by
  intro γ
  funext i
  by_cases hi : i.1 < σ <;> simp [reflectAt, hi]
end SquareMaximality.ClosedWalk
