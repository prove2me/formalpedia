-- Prove2me | solution 1 for Scott1982.InfoSys.LamCon_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:18:51.040908+00:00
-- url     : https://prove2.me/submissions/787f1848-61ba-48fc-985f-561ec81a0115

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset (RawLamToken α)} (hu : LamCon A u) :
    ∀ {v}, v ⊆ u → LamCon A v := by
  rcases hu with ⟨n, hu⟩
  induction n generalizing u with
  | zero =>
    intro v hv
    refine ⟨0, ?_⟩
    change lamAtomFinset v ∈ A.Con ∧ lamFunFinset v = ∅
    rcases (hu : lamAtomFinset u ∈ A.Con ∧ lamFunFinset u = ∅) with ⟨hA, hF⟩
    exact ⟨A.con_subset hA (lamAtomFinset_mono hv),
      Finset.Subset.antisymm
        (fun p hp => by
          have : p ∈ lamFunFinset u := lamFunFinset_mono hv hp
          rw [hF] at this; exact False.elim (Finset.notMem_empty p this))
        (Finset.empty_subset _)⟩
  | succ n ih =>
    intro v hv
    rcases hu with hu | ⟨hA, hWF, hFun⟩
    · exact ih hu hv
    · refine ⟨n + 1, Or.inr ⟨?_, ?_, ?_⟩⟩
      · exact Finset.Subset.antisymm
          (fun x hx => by
            have : x ∈ lamAtomFinset u := lamAtomFinset_mono hv hx
            rw [hA] at this; exact False.elim (Finset.notMem_empty x this))
          (Finset.empty_subset _)
      · intro p hp; exact hWF p (lamFunFinset_mono hv hp)
      · intro s hs hIn
        exact hFun s (fun p hp => lamFunFinset_mono hv (hs hp)) hIn
end Scott1982.InfoSys
