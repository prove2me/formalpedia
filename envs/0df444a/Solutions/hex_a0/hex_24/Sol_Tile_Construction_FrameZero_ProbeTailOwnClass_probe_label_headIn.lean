-- Prove2me | solution 1 for Tile.Construction.FrameZero.ProbeTailOwnClass.probe_label_headIn
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:37:44.404569+00:00
-- url     : https://prove2.me/submissions/7aa96aaa-b57a-4158-9221-b402d7ba0d34

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Option.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Lean.Elab.Tactic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Infix
import Mathlib.Tactic.DeriveFintype
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- The character list of every PROBE state name begins with `PROBE6.`
(`Tile.Construction.Passes.Lift.SpellChars.nameChars`). -/
theorem nameChars_stem (s : State) :
    ∃ r : List Char, Tile.Construction.Passes.Lift.SpellChars.nameChars s = "PROBE6.".toList ++
        r := by
  cases s <;> exact ⟨_, rfl⟩

/-- **Every PROBE state name begins with `PROBE6.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "PROBE6." ++ r := by
  obtain ⟨r, hr⟩ := nameChars_stem s
  refine ⟨String.ofList r, ?_⟩
  rw [Tile.Construction.Passes.Lift.SpellChars.sourceName_eq, hr, String.ofList_append,
      String.ofList_toList]

/-- The north ports (fifteen constructors, both parities; one lemma per constructor). -/
theorem north_headIn_lo {g : NorthPort} (hg : ∃ p s n, g = .lo p s n) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, n, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_ln {g : NorthPort} (hg : ∃ p s n, g = .ln p s n) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, n, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_bi {g : NorthPort} (hg : ∃ p s, g = .bi p s) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_cp {g : NorthPort} (hg : ∃ p s, g = .cp p s) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_branch {g : NorthPort} (hg : ∃ p s b, g = .branch p s b) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_q {g : NorthPort} (hg : ∃ p s b, g = .q p s b) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_d {g : NorthPort} (hg : ∃ p s b, g = .d p s b) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_sa {g : NorthPort} (hg : ∃ p s b, g = .sa p s b) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_store {g : NorthPort} (hg : ∃ tr e, g = .store tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_northPath {g : NorthPort} (hg : ∃ tr e, g = .northPath tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_evenJog {g : NorthPort} (hg : ∃ tr e, g = .evenJog tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_evenDrop {g : NorthPort} (hg : ∃ tr e, g = .evenDrop tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_oddRepair {g : NorthPort} (hg : ∃ tr e, g = .oddRepair tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_returnPath {g : NorthPort} (hg : ∃ tr e, g = .returnPath tr e) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

theorem north_headIn_bridge {g : NorthPort} (hg : ∃ tr e o, g = .bridge tr e o) :
    HeadIn HProbe (labelSpell (.north g)) := by
  obtain ⟨tr, e, o, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := sourceName_stem c
  cases p <;> (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
               simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (first
                 | ((repeat (first | apply HeadIn.append | (exact headIn_of_any (by decide +kernel)))); done)
                 | ((repeat (first | (exact headIn_of_any (by decide +kernel)) | apply HeadIn.append)); done))))

/-- The north ports. -/
theorem north_headIn (g : NorthPort) : HeadIn HProbe (labelSpell (.north g)) := by
  cases g with
  | lo p s n => exact north_headIn_lo ⟨p, s, n, rfl⟩
  | ln p s n => exact north_headIn_ln ⟨p, s, n, rfl⟩
  | bi p s => exact north_headIn_bi ⟨p, s, rfl⟩
  | cp p s => exact north_headIn_cp ⟨p, s, rfl⟩
  | branch p s b => exact north_headIn_branch ⟨p, s, b, rfl⟩
  | q p s b => exact north_headIn_q ⟨p, s, b, rfl⟩
  | d p s b => exact north_headIn_d ⟨p, s, b, rfl⟩
  | sa p s b => exact north_headIn_sa ⟨p, s, b, rfl⟩
  | store tr e => exact north_headIn_store ⟨tr, e, rfl⟩
  | northPath tr e => exact north_headIn_northPath ⟨tr, e, rfl⟩
  | evenJog tr e => exact north_headIn_evenJog ⟨tr, e, rfl⟩
  | evenDrop tr e => exact north_headIn_evenDrop ⟨tr, e, rfl⟩
  | oddRepair tr e => exact north_headIn_oddRepair ⟨tr, e, rfl⟩
  | returnPath tr e => exact north_headIn_returnPath ⟨tr, e, rfl⟩
  | bridge tr e o => exact north_headIn_bridge ⟨tr, e, o, rfl⟩

/-- The guide ports. -/
theorem guide_headIn (p : Parity) (s : State) (port : GuidePort) :
    HeadIn HProbe (labelSpell (.guide p s port)) := by
  obtain ⟨r, hr⟩ := sourceName_stem s
  cases p <;> cases port <;> ((
                                 (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                     paritySpell, guidePortSpell, resetKeySpell]
                                  simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                    String.reduceAppend]
                                  (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
                                      repeat (first
                                          | (exact headIn_of_any (by decide +kernel))
                                          | apply HeadIn.append))))))

/-- The reset-start ports. -/
theorem resetStart_headIn (p : Parity) (key : ResetKey) :
    HeadIn HProbe (labelSpell (.resetStart p key)) := by
  cases key with
  | continueKey => cases p <;> ((
                                   (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                       paritySpell, guidePortSpell, resetKeySpell]
                                    simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                      String.reduceAppend]
                                    (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
                                        repeat (first
                                            | (exact headIn_of_any (by decide +kernel))
                                            | apply HeadIn.append))))))
  | terminalKey => cases p <;> ((
                                   (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                       paritySpell, guidePortSpell, resetKeySpell]
                                    simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                      String.reduceAppend]
                                    (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
                                        repeat (first
                                            | (exact headIn_of_any (by decide +kernel))
                                            | apply HeadIn.append))))))
  | dormant s =>
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases p <;> ((
                    (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                        paritySpell, guidePortSpell, resetKeySpell]
                     simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                       String.reduceAppend]
                     (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.ProbeTailOwnStrings Tile.Construction.Frames.Frozen Tile.Construction.Prefix.EvenSourceLabels in (
                         repeat (first
                             | (exact headIn_of_any (by decide +kernel))
                             | apply HeadIn.append))))))

/-- **Every typed PROBE label begins with a PROBE head**, at both parities. -/
theorem probe_label_headIn_proof (l : Label) : HeadIn HProbe (labelSpell l) := by
  cases l with
  | north g => exact north_headIn g
  | guide p s port => exact guide_headIn p s port
  | resetStart p key => exact resetStart_headIn p key

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.ProbeTailOwnClass in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.ProbeTailOwnStrings in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel) in
open Tile.Construction.Prefix.ProbeState in
open Tile.Construction.Prefix.ProbeReader in
theorem solution :
    ∀ (l : Label),
    HeadIn HProbe (labelSpell l) :=
  @Tile.Construction.FrameZero.ProbeTailOwnClass.probe_label_headIn_proof
end
