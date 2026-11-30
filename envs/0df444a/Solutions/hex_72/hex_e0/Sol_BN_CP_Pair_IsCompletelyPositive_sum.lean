-- Prove2me | solution 1 for BN.CP.Pair.IsCompletelyPositive.sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:24.029485+00:00
-- url     : https://prove2.me/submissions/bef7ab82-0122-4df7-8d70-43979bf24ada

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {q : ℕ} (C : Fin q → Matrix n n ℝ)
    (hC : ∀ a, IsCompletelyPositive (C a)) :
    IsCompletelyPositive (∑ a, C a) := by
  induction q with
  | zero =>
    refine ⟨0, fun _ => 0, fun _ _ => le_rfl, ?_⟩
    simp
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (hC 0).add (ih (fun a => C a.succ) fun a => hC a.succ)
end IsCompletelyPositive
end BN
