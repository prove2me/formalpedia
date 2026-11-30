-- Prove2me | solution 1 for Scott1982.InfoSys.LamConN_fun_wf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:19:30.765842+00:00
-- url     : https://prove2.me/submissions/071334b4-9726-4fae-9646-c706ff072423

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_57.hex_0d.Thm_Scott1982_InfoSys_LamConN_mono

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {n : ℕ} {u : Finset (RawLamToken α)}
    {p : List (RawLamToken α) × List (RawLamToken α)}
    (hu : LamConN A (n + 1) u) (hp : p ∈ lamFunFinset u) :
    LamConN A n (listToFinset p.1) ∧ LamConN A n (listToFinset p.2) := by
  have aux {m : ℕ} {w : Finset (RawLamToken α)}
      (hw : LamConN A m w) (hq : p ∈ lamFunFinset w) :
      ∃ k, k + 1 ≤ m ∧
        LamConN A k (listToFinset p.1) ∧ LamConN A k (listToFinset p.2) := by
    induction m generalizing w with
    | zero =>
      exact False.elim (by
        have : p ∈ (∅ : Finset _) := by rw [← hw.2]; exact hq
        exact Finset.notMem_empty p this)
    | succ m ih =>
      rcases hw with hw | ⟨_, hWF, _⟩
      · rcases ih hw hq with ⟨k, hk, hk'⟩
        exact ⟨k, Nat.le_succ_of_le hk, hk'⟩
      · exact ⟨m, Nat.le_refl _, hWF p hq⟩
  rcases aux hu hp with ⟨k, hk, h1, h2⟩
  have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
  exact ⟨LamConN_mono A hk' h1, LamConN_mono A hk' h2⟩
end Scott1982.InfoSys
