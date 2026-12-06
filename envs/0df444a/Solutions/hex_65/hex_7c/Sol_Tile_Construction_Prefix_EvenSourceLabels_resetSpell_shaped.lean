-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:35:58.281796+00:00
-- url     : https://prove2.me/submissions/630034ff-917b-42d2-bcbb-a0bbf14c540d

import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Prelude
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem stemmed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : StemC pc) :
    Stemmed p := by
  subst hp
  unfold Stemmed
  rw [String.toList_ofList]
  exact h

/-- `Stemmed` is stable under appending. -/
theorem Stemmed.append {ℓ : String} (h : Stemmed ℓ) (x : String) : Stemmed (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  refine ⟨p, hp, hpre.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

/-- **Every PROBE reset port is shaped.** -/
theorem resetSpell_shaped_proof (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Shaped (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge p ph i =>
    cases ph <;>
      (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeResetLN.phaseStem]
       ((
           (try simp only [← String.append_assoc, String.reduceAppend]
            refine ⟨?_, ?_⟩
            · repeat (first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | apply Stemmed.append)
            · first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                               exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))))))))
  | lower p first =>
    cases first <;>
      (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
       simp only [Bool.false_eq_true, ↓reduceIte]
       ((
           (try simp only [← String.append_assoc, String.reduceAppend]
            refine ⟨?_, ?_⟩
            · repeat (first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | apply Stemmed.append)
            · first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                               exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))))))))
  | launch p => exact probeSpell_shaped _
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))

end Tile.Construction.Prefix.EvenSourceLabels



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenSourceLabels in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
theorem solution :
    ∀ (p : Tile.Construction.Prefix.ProbeResetLN.Port),
    Shaped (Tile.Construction.Prefix.ProbeResetLN.spell p) :=
  @Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped_proof
end
