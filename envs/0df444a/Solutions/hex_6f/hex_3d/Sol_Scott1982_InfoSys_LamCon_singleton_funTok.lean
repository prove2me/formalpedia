-- Prove2me | solution 1 for Scott1982.InfoSys.LamCon_singleton_funTok
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:19:01.087166+00:00
-- url     : https://prove2.me/submissions/4fefd6cc-d3eb-4c03-bd6e-a7de6bcb4eb2

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_57.hex_0d.Thm_Scott1982_InfoSys_LamConN_mono
import Theorems.hex_66.hex_61.Thm_Scott1982_InfoSys_LamConN_empty

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (u v : List (RawLamToken α))
    (hu : LamCon A (listToFinset u)) (hv : LamCon A (listToFinset v)) :
    LamCon A ({.funTok u v} : Finset (RawLamToken α)) := by
  rcases hu with ⟨n, hu⟩
  rcases hv with ⟨m, hv⟩
  let k := max n m
  refine ⟨k + 1, Or.inr ⟨?_, ?_, ?_⟩⟩
  · exact lamAtomFinset_singleton_funTok u v
  · intro p hp
    have : p = (u, v) := by
      have h := Finset.mem_singleton.mp (by
        rw [← lamFunFinset_singleton_funTok u v]; exact hp)
      exact h
    subst this
    exact ⟨LamConN_mono A (Nat.le_max_left n m) hu,
      LamConN_mono A (Nat.le_max_right n m) hv⟩
  · intro s hs hIn
    have hFun : lamFunFinset ({.funTok u v} : Finset (RawLamToken α)) = {(u, v)} :=
      lamFunFinset_singleton_funTok u v
    rw [hFun] at hs
    if hmem : (u, v) ∈ s then
      have hsin : s = {(u, v)} := by
        ext p
        constructor
        · intro hp
          exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp (hs hp))
        · intro hp
          have : p = (u, v) := Finset.mem_singleton.mp hp
          subst this; exact hmem
      subst hsin
      rw [lamOutputUnion_singleton]
      exact LamConN_mono A (Nat.le_max_right n m) hv
    else
      have hempty : s = ∅ := by
        ext p
        constructor
        · intro hp
          exact False.elim (hmem (by
            have : p = (u, v) := Finset.mem_singleton.mp (hs hp)
            subst this; exact hp))
        · intro hp
          exact False.elim (Finset.notMem_empty p hp)
      subst hempty
      exact LamConN_empty A k
end Scott1982.InfoSys
