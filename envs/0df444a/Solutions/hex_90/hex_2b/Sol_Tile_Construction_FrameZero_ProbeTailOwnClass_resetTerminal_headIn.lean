-- Prove2me | solution 1 for Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-24T17:07:31.304982+00:00
-- url     : https://prove2.me/submissions/6b3acbd2-37db-4375-9599-7c43b5cfe2a6

import Init.Core
import Init.Data.Char.Basic
import Init.Data.Option.Basic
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
import Lean.Elab.Tactic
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

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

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

theorem resetTerminal_headIn_proof (p : Bool) : P5Cls (Tile.Construction.Race.Race55Source.baseSpell
    (.resetTerminal p)) := by
  cases p
  · exact headIn_of_any (by decide)
  · exact headIn_of_any (by decide)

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
    ∀ (p : Bool),
    P5Cls (Tile.Construction.Race.Race55Source.baseSpell
    (.resetTerminal p)) :=
  @Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn_proof
end
