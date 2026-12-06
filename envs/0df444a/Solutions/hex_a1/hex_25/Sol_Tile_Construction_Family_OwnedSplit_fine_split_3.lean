-- Prove2me | solution 3 for Tile.Construction.Family.OwnedSplit.fine_split
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:32:43.639139+00:00
-- url     : https://prove2.me/submissions/f6da1980-a47e-48f6-beef-523d7da36252

import Definitions.hex_b0.hex_69.Def_Tile_Construction_Family_OwnedStation
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

/-- **Every Q6SER state name begins with `Q6SER.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "Q6SER." ++ r := by
  have key : HeadIn ["Q6SER."] (sourceName s) := by
    cases s <;> simp only [sourceName] <;> ((
                                                                                           repeat (first
                                                                                               | (exact headIn_of_any (by decide +kernel))
                                                                                               | apply HeadIn.append)))
  obtain ⟨p, hp, t, ht⟩ := key
  rcases List.mem_singleton.mp hp with rfl
  refine ⟨String.ofList t, ?_⟩
  calc sourceName s = String.ofList (sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedStation
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

open Tile.Construction.Prefix.Station

open Tile.Construction.Family.OwnedFamOddHeads (NorthOdd)

theorem tame_odd {g : NorthPort} (h : Tame g) : NorthOdd g := by
  cases g <;> first | exact h | exact h.1

end Tile.Construction.Family.OwnedStation



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads, given by its position `k`, is a prefix: only that one prefix test is evaluated. -/
theorem headIn_of_index {H : List String} {ℓ : String} (k : Nat) (hk : k < H.length)
    (h : (H[k]'hk).toList.isPrefixOf ℓ.toList = true) : HeadIn H ℓ :=
  ⟨H[k]'hk, List.getElem_mem hk, List.isPrefixOf_iff_prefix.mp h⟩

/-- **The odd north ports**: the launch port, the reader port `ln o head 0`, or a spelling
under `Hrest` (one lemma per constructor). -/
theorem north_split_lo_bad {g : NorthPort} (hg : ∃ p n, g = .lo p (.bad) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 13 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_done {g : NorthPort} (hg : ∃ p n, g = .lo p (.done) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 14 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_d0 {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.d0 pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 14 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_d1 {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.d1 pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 14 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_mark {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.mark pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 15 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_a {g : NorthPort} (hg : ∃ p n i sv pp, g = .lo p (.a i sv pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, i, sv, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 16 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_b {g : NorthPort} (hg : ∃ p n i pp, g = .lo p (.b i pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, i, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 13 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_body {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.body pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 13 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_probe {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.probe pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 17 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_lo_ending {g : NorthPort} (hg : ∃ p n pp, g = .lo p (.ending pp) n) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, n, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 18 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_bad {g : NorthPort} (hg : ∃ p e, g = .ln p (.bad) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 19 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_done {g : NorthPort} (hg : ∃ p e, g = .ln p (.done) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 20 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_d0 {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.d0 pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 20 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_d1 {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.d1 pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 20 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_mark {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.mark pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 21 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_a {g : NorthPort} (hg : ∃ p e i sv pp, g = .ln p (.a i sv pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, i, sv, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 22 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_b {g : NorthPort} (hg : ∃ p e i pp, g = .ln p (.b i pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, i, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 19 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_body {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.body pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 19 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_probe {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.probe pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 23 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_ending {g : NorthPort} (hg : ∃ p e pp, g = .ln p (.ending pp) e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, e, pp, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
   simp only [↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 24 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_ln_head {g : NorthPort} (hg : ∃ p i, g = .ln p .head i) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, i, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨iv, hi⟩ := i
  have hv : iv = 0 ∨ iv = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell, sourceName]
     simp only [Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, String.reduceAppend]
     (repeat (first | (exact headIn_of_index 25 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_bi {g : NorthPort} (hg : ∃ p s, g = .bi p s) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 0 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_cp {g : NorthPort} (hg : ∃ p s, g = .cp p s) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 1 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_branch {g : NorthPort} (hg : ∃ p s b, g = .branch p s b) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 2 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_q {g : NorthPort} (hg : ∃ p s b, g = .q p s b) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 3 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_d {g : NorthPort} (hg : ∃ p s b, g = .d p s b) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 4 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_sa {g : NorthPort} (hg : ∃ p s b, g = .sa p s b) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 5 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_store {g : NorthPort} (hg : ∃ tr e, g = .store tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 6 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_northPath {g : NorthPort} (hg : ∃ tr e, g = .northPath tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 7 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_evenJog {g : NorthPort} (hg : ∃ tr e, g = .evenJog tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 8 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_evenDrop {g : NorthPort} (hg : ∃ tr e, g = .evenDrop tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 9 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_oddRepair {g : NorthPort} (hg : ∃ tr e, g = .oddRepair tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 10 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_returnPath {g : NorthPort} (hg : ∃ tr e, g = .returnPath tr e) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 11 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem north_split_bridge {g : NorthPort} (hg : ∃ tr e o, g = .bridge tr e o) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  obtain ⟨tr, e, o, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  right; right
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 12 (by decide) (by decide +kernel)) | apply HeadIn.append)))

/-- The odd north ports. -/
theorem north_split (g : NorthPort) (h : NorthOdd g) :
    (∃ n, g = .lo true .head n) ∨ g = .ln true .head 0 ∨ HeadIn Hrest (northPortSpell g) := by
  cases g with
  | lo p s n =>
    cases s with
    | head =>
      dsimp only [NorthOdd] at h
      subst h
      exact Or.inl ⟨n, rfl⟩
    | bad => exact north_split_lo_bad ⟨p, n, rfl⟩ h
    | done => exact north_split_lo_done ⟨p, n, rfl⟩ h
    | d0 pp => exact north_split_lo_d0 ⟨p, n, pp, rfl⟩ h
    | d1 pp => exact north_split_lo_d1 ⟨p, n, pp, rfl⟩ h
    | mark pp => exact north_split_lo_mark ⟨p, n, pp, rfl⟩ h
    | a i sv pp => exact north_split_lo_a ⟨p, n, i, sv, pp, rfl⟩ h
    | b i pp => exact north_split_lo_b ⟨p, n, i, pp, rfl⟩ h
    | body pp => exact north_split_lo_body ⟨p, n, pp, rfl⟩ h
    | probe pp => exact north_split_lo_probe ⟨p, n, pp, rfl⟩ h
    | ending pp => exact north_split_lo_ending ⟨p, n, pp, rfl⟩ h
  | ln p s e =>
    cases s with
    | head => exact north_split_ln_head ⟨p, e, rfl⟩ h
    | bad => exact north_split_ln_bad ⟨p, e, rfl⟩ h
    | done => exact north_split_ln_done ⟨p, e, rfl⟩ h
    | d0 pp => exact north_split_ln_d0 ⟨p, e, pp, rfl⟩ h
    | d1 pp => exact north_split_ln_d1 ⟨p, e, pp, rfl⟩ h
    | mark pp => exact north_split_ln_mark ⟨p, e, pp, rfl⟩ h
    | a i sv pp => exact north_split_ln_a ⟨p, e, i, sv, pp, rfl⟩ h
    | b i pp => exact north_split_ln_b ⟨p, e, i, pp, rfl⟩ h
    | body pp => exact north_split_ln_body ⟨p, e, pp, rfl⟩ h
    | probe pp => exact north_split_ln_probe ⟨p, e, pp, rfl⟩ h
    | ending pp => exact north_split_ln_ending ⟨p, e, pp, rfl⟩ h
  | bi p s => exact north_split_bi ⟨p, s, rfl⟩ h
  | cp p s => exact north_split_cp ⟨p, s, rfl⟩ h
  | branch p s b => exact north_split_branch ⟨p, s, b, rfl⟩ h
  | q p s b => exact north_split_q ⟨p, s, b, rfl⟩ h
  | d p s b => exact north_split_d ⟨p, s, b, rfl⟩ h
  | sa p s b => exact north_split_sa ⟨p, s, b, rfl⟩ h
  | store tr e => exact north_split_store ⟨tr, e, rfl⟩ h
  | northPath tr e => exact north_split_northPath ⟨tr, e, rfl⟩ h
  | evenJog tr e => exact north_split_evenJog ⟨tr, e, rfl⟩ h
  | evenDrop tr e => exact north_split_evenDrop ⟨tr, e, rfl⟩ h
  | oddRepair tr e => exact north_split_oddRepair ⟨tr, e, rfl⟩ h
  | returnPath tr e => exact north_split_returnPath ⟨tr, e, rfl⟩ h
  | bridge tr e o => exact north_split_bridge ⟨tr, e, o, rfl⟩ h

/-- The wrapped odd north ports are spelled under the wrapped heads of `Hrest`. -/
theorem wrapped_headIn_lo {g : NorthPort} (hg : ∃ p s n, g = .lo p s n) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, n, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 26 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_ln {g : NorthPort} (hg : ∃ p s n, g = .ln p s n) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, n, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 27 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_bi {g : NorthPort} (hg : ∃ p s, g = .bi p s) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 28 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_cp {g : NorthPort} (hg : ∃ p s, g = .cp p s) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 29 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_branch {g : NorthPort} (hg : ∃ p s b, g = .branch p s b) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 30 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_q {g : NorthPort} (hg : ∃ p s b, g = .q p s b) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 31 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_d {g : NorthPort} (hg : ∃ p s b, g = .d p s b) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 32 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_sa {g : NorthPort} (hg : ∃ p s b, g = .sa p s b) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨p, s, b, rfl⟩ := hg
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 33 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_store {g : NorthPort} (hg : ∃ tr e, g = .store tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 34 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_northPath {g : NorthPort} (hg : ∃ tr e, g = .northPath tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 35 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_evenJog {g : NorthPort} (hg : ∃ tr e, g = .evenJog tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 36 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_evenDrop {g : NorthPort} (hg : ∃ tr e, g = .evenDrop tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 37 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_oddRepair {g : NorthPort} (hg : ∃ tr e, g = .oddRepair tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 38 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_returnPath {g : NorthPort} (hg : ∃ tr e, g = .returnPath tr e) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 39 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn_bridge {g : NorthPort} (hg : ∃ tr e o, g = .bridge tr e o) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  obtain ⟨tr, e, o, rfl⟩ := hg
  obtain ⟨p, c, rb, wb, n⟩ := tr
  dsimp only [NorthOdd] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem c
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 40 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem wrapped_headIn (g : NorthPort) (h : NorthOdd g) :
    HeadIn Hrest (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n => exact wrapped_headIn_lo ⟨p, s, n, rfl⟩ h
  | ln p s n => exact wrapped_headIn_ln ⟨p, s, n, rfl⟩ h
  | bi p s => exact wrapped_headIn_bi ⟨p, s, rfl⟩ h
  | cp p s => exact wrapped_headIn_cp ⟨p, s, rfl⟩ h
  | branch p s b => exact wrapped_headIn_branch ⟨p, s, b, rfl⟩ h
  | q p s b => exact wrapped_headIn_q ⟨p, s, b, rfl⟩ h
  | d p s b => exact wrapped_headIn_d ⟨p, s, b, rfl⟩ h
  | sa p s b => exact wrapped_headIn_sa ⟨p, s, b, rfl⟩ h
  | store tr e => exact wrapped_headIn_store ⟨tr, e, rfl⟩ h
  | northPath tr e => exact wrapped_headIn_northPath ⟨tr, e, rfl⟩ h
  | evenJog tr e => exact wrapped_headIn_evenJog ⟨tr, e, rfl⟩ h
  | evenDrop tr e => exact wrapped_headIn_evenDrop ⟨tr, e, rfl⟩ h
  | oddRepair tr e => exact wrapped_headIn_oddRepair ⟨tr, e, rfl⟩ h
  | returnPath tr e => exact wrapped_headIn_returnPath ⟨tr, e, rfl⟩ h
  | bridge tr e o => exact wrapped_headIn_bridge ⟨tr, e, o, rfl⟩ h

/-- The tame labels that are not north ports are spelled under `Hrest`. -/
theorem tame_headIn_guide_entrance {l : Label} (hl : ∃ p s, l = .guide p s (.entrance)) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 41 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_guide_edge {l : Label} (hl : ∃ p s i, l = .guide p s (.edge i)) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, i, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 42 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_guide_fork {l : Label} (hl : ∃ p s, l = .guide p s (.fork)) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 43 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_dormant {l : Label} (hl : ∃ p s, l = .resetStart p (.dormant s)) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 45 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_doubleIn {l : Label} (hl : ∃ p s b, l = .doubleIn p s b) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, b, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 46 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_doubleOut {l : Label} (hl : ∃ p s b, l = .doubleOut p s b) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, b, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 47 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_doubleEdge {l : Label} (hl : ∃ p s b i, l = .doubleEdge p s b i) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, b, i, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 48 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_markIn {l : Label} (hl : ∃ p s, l = .markIn p s) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 49 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn_markEdge {l : Label} (hl : ∃ p s i, l = .markEdge p s i) (h : TameL l) :
    HeadIn Hrest (labelSpell l) := by
  obtain ⟨p, s, i, rfl⟩ := hl
  dsimp only [TameL] at h
  subst h
  obtain ⟨r, hr⟩ := sourceName_stem s
  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell, paritySpell, guidePortSpell, resetKeySpell]
   simp only [hr, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
   (repeat (first | (exact headIn_of_index 50 (by decide) (by decide +kernel)) | apply HeadIn.append)))

theorem tame_headIn (l : Label) (h : TameL l) (hn : ∀ g, l ≠ .north g) :
    HeadIn Hrest (labelSpell l) := by
  cases l with
  | north g => exact absurd rfl (hn g)
  | downDown l' =>
    cases l' with
    | north g => exact wrapped_headIn g h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    cases port with
    | entrance => exact tame_headIn_guide_entrance ⟨p, s, rfl⟩ h
    | edge i => exact tame_headIn_guide_edge ⟨p, s, i, rfl⟩ h
    | fork => exact tame_headIn_guide_fork ⟨p, s, rfl⟩ h
  | resetStart p key =>
    cases key with
    | complete =>
      dsimp only [TameL] at h
      subst h
      exact headIn_of_index 44 (by decide) (by decide +kernel)
    | dormant s => exact tame_headIn_dormant ⟨p, s, rfl⟩ h
  | doubleIn p s b => exact tame_headIn_doubleIn ⟨p, s, b, rfl⟩ h
  | doubleOut p s b => exact tame_headIn_doubleOut ⟨p, s, b, rfl⟩ h
  | doubleEdge p s b i => exact tame_headIn_doubleEdge ⟨p, s, b, i, rfl⟩ h
  | markIn p s => exact tame_headIn_markIn ⟨p, s, rfl⟩ h
  | markEdge p s i => exact tame_headIn_markEdge ⟨p, s, i, rfl⟩ h
  | backwriteIn => exact headIn_of_index 51 (by decide) (by decide +kernel)
  | backwriteEdge i =>
    dsimp only [labelSpell]
    (repeat (first | (exact headIn_of_index 52 (by decide) (by decide +kernel)) | apply HeadIn.append))
  | backwriteResume => exact headIn_of_index 51 (by decide) (by decide +kernel)

/-- **The fine odd labels**: the launch port, the reader port `ln o head 0`, or a spelling
under `Hrest`. -/
theorem fine_split_proof (l : Label) (h : FineL l) :
    (∃ n, l = .north (.lo true .head n)) ∨ l = .north (.ln true .head 0) ∨
      HeadIn Hrest (labelSpell l) := by
  have hnorth : ∀ g, NorthOdd g → (∃ n, Label.north g = .north (.lo true .head n)) ∨
      Label.north g = .north (.ln true .head 0) ∨ HeadIn Hrest (labelSpell (.north g)) := by
    intro g hg
    rcases north_split g hg with ⟨n, rfl⟩ | rfl | h3
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h3)
  rcases h with h | ⟨g, rfl, ho⟩
  · by_cases hn : ∃ g, l = .north g
    · obtain ⟨g, rfl⟩ := hn
      exact hnorth g (tame_odd h)
    · exact Or.inr (Or.inr (tame_headIn l h (fun g hg => hn ⟨g, hg⟩)))
  · exact hnorth g ho

end Tile.Construction.Family.OwnedSplit



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedSplit in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamOddHeads in
open Tile.Construction.Family.OwnedStation in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
theorem solution :
    ∀ (l : Label) (h : FineL l),
    (∃ n, l = .north (.lo true .head n)) ∨ l = .north (.ln true .head 0) ∨
      HeadIn Hrest (labelSpell l) :=
  @Tile.Construction.Family.OwnedSplit.fine_split_proof
end
