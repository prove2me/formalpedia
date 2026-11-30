-- Prove2me | solution 1 for Scott1982.InfoSys.LamConN_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:16:10.333977+00:00
-- url     : https://prove2.me/submissions/b24e8233-c29e-49c7-b65a-dccb68d54784

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (n : ℕ) : LamConN A n (∅ : Finset (RawLamToken α)) := by
  induction n with
  | zero =>
    change lamAtomFinset ∅ ∈ A.Con ∧ lamFunFinset ∅ = ∅
    rw [lamAtomFinset_empty, lamFunFinset_empty]
    exact ⟨A.con_empty, rfl⟩
  | succ n ih => exact Or.inl ih
end Scott1982.InfoSys
