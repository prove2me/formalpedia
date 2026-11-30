-- Prove2me | solution 1 for Scott1982.InfoSys.LamConN_insert_of_ent_atom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:16.873006+00:00
-- url     : https://prove2.me/submissions/7d8c854b-3f5f-4fd7-805f-74cfd5400357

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
theorem _root_.solution {n : ℕ} {u : Finset (RawLamToken α)} {x : α}
    (ht : LamEntN A n u (.atom x)) : LamConN A n (insert (.atom x) u) := by
  induction n generalizing u with
  | zero =>
    rcases ht with ⟨⟨_, hF⟩, _, hEnt⟩
    exact ⟨by rw [lamAtomFinset_insert_atom]; exact A.ent_con hEnt,
      by rw [lamFunFinset_insert_atom]; exact hF⟩
  | succ n ih =>
    rcases ht with ht | ⟨_, hF, _, hEnt⟩
    · exact Or.inl (ih ht)
    · exact LamConN_mono A (Nat.zero_le (n + 1))
        ⟨by rw [lamAtomFinset_insert_atom]; exact A.ent_con hEnt,
          by rw [lamFunFinset_insert_atom]; exact hF⟩
end Scott1982.InfoSys
