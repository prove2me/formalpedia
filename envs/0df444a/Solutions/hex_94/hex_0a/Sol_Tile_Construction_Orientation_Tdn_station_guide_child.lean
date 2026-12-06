-- Prove2me | solution 1 for Tile.Construction.Orientation.Tdn.station_guide_child
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:44:46.833843+00:00
-- url     : https://prove2.me/submissions/13623bd1-6187-49d0-ad67-8a4ed95c66cd

import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
import Theorems.hex_b0.hex_d0.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_star_station_internal
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Aesop.Search.Queue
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
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Init.Tactics
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Consecutive source indices name the same point at their common edge. -/
theorem guide_next_is_successor (i : Fin 63) (hi : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, hi⟩ ∧
    thisPoint i = prevPoint ⟨i.val + 1, hi⟩ := by
  constructor <;> simp [nextPoint, thisPoint, prevPoint] <;> congr 1 <;> omega

/-- Every source guide step is unit axis-aligned, so its two tile faces are
opposite. This finite check covers only the 62 adjacent point pairs. -/
theorem guide_adjacent_opposite (i : Fin 63) (hi : i.val + 1 < 63) :
    (toward (thisPoint i) (nextPoint i)).opposite =
      toward (nextPoint i) (thisPoint i) := by
  decide +revert

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys mem_stockG_ctx)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

@[simp] theorem tdn_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- **Equal station spellings come from the same constructor.** -/
theorem codeG_eq {a a' : GLab} (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellG_head a'
  exact sep_of_pairwise tagsN_pairwise (codeG_lt a) (codeG_lt a') (hr ▸ hr' ▸ h)

/-- The store edge separates. -/
theorem storeEdge_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r =
          r' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction separates. -/
theorem inout_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

theorem inout_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

set_option linter.unusedSimpArgs false in
/-- **Injectivity of the base TDN station spelling** on canonical non-shear labels. -/
theorem spellN_inj_base (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (hs : NSN a = true) (hs' : NSN a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hsh := shp_of_code a' ha' hs'
  rw [← codeG_eq h] at hsh
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL] at hsh
     first
     | obtain ⟨_, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, _, rfl⟩ := hsh
     dsimp only [spellG, spellN, spellBase,
       Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
       Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
       Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
       Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
       Tile.Construction.Passes.Tdn.Station.localLab,
       Tile.Construction.Passes.Tdn.Station.transitionLab,
       Tile.Construction.Passes.Tdn.Station.transitionFields,
       Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
       Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
       List.cons_append, List.nil_append,
       intercalate1, intercalate2, intercalate3, intercalate4, intercalate5, intercalate6,
       intercalate7] at h
     simp (disch := decide) [parityName_toList_append_inj, storeEdge_toList_inj,
       storeEdge_toList_append_inj, inout_toList_inj, inout_toList_append_inj] at h ⊢
     simp_all [Fin.ext_iff])

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

theorem shearN_ne (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[tdn,".toList ++ rest := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  have h19 : tagsN[19]'(by decide) = "c43-r1-shear[tdn,".toList := by
    dsimp only [tagsN]; simp
  have h2 : tagsN[codeG a]'(codeG_lt a) ++ r = tagsN[19]'(by decide) ++ rest := by
    rw [h19, ← hr, h]
  exact code_ne_shear a ha hs (sep_of_pairwise tagsN_pairwise (codeG_lt a) (by decide) h2)

/-- **The TDN station spelling is injective on the canonical labels** (outright). -/
theorem spellN_inj (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NSN a <;> cases hs' : NSN a'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k2, rfl⟩ := shearN_form hs'
    rw [shearN_toList, shearN_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k2 h2
    have hc : ∀ (j : Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, privBase]
    have := spellN_inj_base _ _ (hc j p b l k ha).1 (hc j' p' b' l' k ha').1 (hc j p b l k ha).2
      (hc j' p' b' l' k ha').2 hab
    cases this
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    rw [shearN_toList] at h'
    exact absurd h'.symm (shearN_ne a' ha' hs' _)
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    rw [shearN_toList] at h'
    exact absurd h' (shearN_ne a ha hs _)
  · exact spellN_inj_base a a' ha ha' hs hs' h'

theorem entsN_okN : ∀ p b : Bool,
    ((entsN p b).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okN l | none => true)) = true := by
  intro p b
  cases p <;> cases b <;> decide +kernel

theorem tagN_canon (j : Pass) (p b : Bool) (l : LL) (hl : okN l = true) :
    CanonN (tag j p b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, CanonN, okN, isCur, privBase]

theorem stockN_canon {t : PhysicalTile 3 GLab} (ht : t ∈ stockG) {d : Direction 3} {a : GLab}
    (ha : t d = some a) : CanonN a = true := by
  unfold stockG at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp h
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    simp only [relabel] at ha
    cases hl : en.t d with
    | none => rw [hl] at ha; cases ha
    | some l =>
        rw [hl] at ha
        cases ha
        have h1 := List.all_eq_true.mp (entsN_okN p b) en hen
        have h2 := List.all_eq_true.mp h1 d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        rw [hl] at h2
        exact tagN_canon j p b l h2
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp h
    simp only [t0Tile] at ha
    split_ifs at ha
    · cases ha; rfl

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN dirG_tag_nonpriv mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

theorem stationN_ent (j : Pass) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellN j p b) m.2 = strTile j p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Passes.Tdn.InternalStationReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN allShapesN recv_in)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem input_canon (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    CanonN (tag j p b (inLab en)) = true := by
  apply Tile.Construction.Passes.Tdn.StationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

theorem input_not_reset (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    inLab en ≠ .reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [Tile.Construction.Passes.Lift.Lift1J.inOK, reset,
      Tile.Construction.Passes.Lift.Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at admissible
  cases admissible

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

namespace Z10B

end Z10B

end StationNamespace

namespace SourceAlphabet

end SourceAlphabet

namespace DelayFields

end DelayFields

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver



end

-- source: Tile.Construction.Orientation.Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The frame rotation commutes with the opposite face. -/
theorem rot_opp (f : Fin 4) : ∀ x : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f x).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f x.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

section LaunchReceiver

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchReceiver

section LaunchExtras

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchExtras

section LaunchInstalled

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory (Fam)

end LaunchInstalled

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end NP

namespace LftWalk

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end LftWalk

namespace Z10BWalk

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

end Z10BWalk

section LaunchAway

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.Construction.Family.F0TaggedCore

end LaunchAway

section LaunchReceiverFinal

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

end LaunchReceiverFinal

/-- A private station label is canonical in its context (its tag is the entry's own tag). -/
theorem tag_canon_priv {j : Pass} {p : Bool} {b : Bool}
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) :
    Tile.Construction.Probe.SpellFaithful3.CanonN (Tile.Construction.Passes.Tdn.StructJ.tag j p b
        (Tile.Construction.Passes.Lift.Lift1J.inLab en)) = true :=
  Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_canon j p b en hen

/-- A non-private label's tag is canonical (the tag normalises the LO level bit). -/
theorem tag_canon_nonpriv {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) :
    Tile.Construction.Probe.SpellFaithful3.CanonN (Tile.Construction.Passes.Tdn.StructJ.tag j p b
        l) = true := by
  cases l <;> simp_all [Tile.Construction.Passes.Lift.Lift1J.isPriv,
      Tile.Construction.Passes.Tdn.StructJ.tag, Tile.Construction.Probe.SpellFaithful3.CanonN,
    Tile.Construction.Passes.Lift.Lift1J.isCur]

theorem isPriv_key (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Lift.Lift1J.isPriv (key l) =
    Tile.Construction.Passes.Lift.Lift1J.isPriv l := by
  cases l <;> rfl

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward guide_next_is_successor guide_adjacent_opposite)

/-- The last guide piece does not face the fork tile's `xm` input. -/
theorem guide_last_toward :
    toward (thisPoint (⟨62, by decide⟩ : Fin 63)) (nextPoint (⟨62, by decide⟩ : Fin 63)) ≠
      Tile.Checker.TreeStock.xm := by
  decide +kernel

/-- The receiving face of a guide edge port is the face looking along the previous step. -/
theorem guideInDir_outgoing (i : Fin 63) (hi : i.val + 1 < 63) :
    Tile.Construction.Passes.Lift.Lift1J.guideInDir
        (Tile.Construction.Passes.Lift.Lft1Guide.outgoing i) =
      toward (nextPoint i) (thisPoint i) := by
  have hout : Tile.Construction.Passes.Lift.Lft1Guide.outgoing i =
      Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge ⟨i.val, by omega⟩ := by
    simp [Tile.Construction.Passes.Lift.Lft1Guide.outgoing, hi]
  rw [hout]
  obtain ⟨hnext, hprev⟩ := guide_next_is_successor i hi
  simp only [Tile.Construction.Passes.Lift.Lift1J.guideInDir, ← hnext, ← hprev]

/-- A station label whose tag is a guide-port reader label is that guide port. -/
theorem tag_guide {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    {g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort}
    (h : Tile.Construction.Passes.Tdn.StructJ.tag j p b l =
        Tile.Construction.Passes.Tdn.StructJ.GLab.rdr j p (.guide g)) :
    l = .guide g := by
  match l with
  | .guide g' =>
      simp only [Tile.Construction.Passes.Tdn.StructJ.tag] at h
      cases h
      rfl
  | .lo nxt n => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .ln e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bi => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .cp => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .branch v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .q v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .d v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .sa v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .store e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .northPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenJog e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenDrop e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .oddRepair k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .returnPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bridge k o => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .reset => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .shear l k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .missing => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h

/-- The receiving face of an entry is the formula face of its label. -/
theorem entry_ind (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv (Tile.Construction.Passes.Lift.Lift1J.inLab
        en) = false) :
    en.ind = Tile.Construction.Passes.Lift.Lift1J.dirF
        (Tile.Construction.Passes.Lift.Lift1J.inLab en) := by
  rw [← (Tile.Construction.Passes.Tdn.StructJ.recv_in j p b
      (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b) en hen).2,
    Tile.Construction.Passes.Tdn.StructJ.dirG_tag_nonpriv j p b _ hp]

/-- A guide-port spelling identifies the entry's receiving label. -/
theorem inLab_of_spell_guide {j : Pass} {p b : Bool} (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
        (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort)
    (h : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide g) =
      Tile.Construction.Passes.Tdn.StructJ.spellN j p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en)) :
    Tile.Construction.Passes.Lift.Lift1J.inLab en = Tile.Construction.Passes.Lift.Lift1J.LL.guide
        g := by
  have htag : Tile.Construction.Passes.Tdn.StructJ.tag j p b
      (Tile.Construction.Passes.Lift.Lift1J.LL.guide g) =
      Tile.Construction.Passes.Tdn.StructJ.tag j p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en) := by
    refine Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ rfl (tag_canon_priv en hen) ?_
    rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag,
        Tile.Construction.Passes.Tdn.StructJ.spellG_tag]
    exact h
  exact tag_guide htag.symm

/-- **The guide entry of index `i`**: the piece `i` of `guidePieceL` receives its incoming port.
Uniform in `i`; no guide piece is enumerated. -/
theorem guide_entry (j : Pass) (p b : Bool) (i : Fin 63) :
    ∃ n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
      Tile.Construction.Passes.Lift.Lift1J.inLab n = Tile.Construction.Passes.Lift.Lift1J.LL.guide
          (Tile.Construction.Passes.Lift.Lft1Guide.incoming i) := by
  have hm : ((pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 : Position 3),
      Tile.Construction.Passes.Lift.Lift1J.guideTileL i) ∈
          Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    unfold Tile.Construction.Passes.Tdn.StructJ.stationN
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  obtain ⟨en, hen, hen'⟩ := Tile.Construction.Passes.Tdn.StationOrient.stationN_ent j p b _ hm
  refine ⟨en, hen, ?_⟩
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en hen).1
  have hpt : (Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind).map
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b) =
      some (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    have h1 := congrFun hen' en.ind
    simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel] at h1
    rw [h1, hface]
    rfl
  by_cases hin : en.ind = toward (thisPoint i) (prevPoint i)
  · have hval : Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind =
        some (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            (Tile.Construction.Passes.Lift.Lft1Guide.incoming i)) := by
      simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hin]
    rw [hval, Option.map_some, Option.some.injEq] at hpt
    exact inLab_of_spell_guide en hen _ hpt
  · by_cases hout : en.ind = toward (thisPoint i) (nextPoint i)
    · have hne : toward (thisPoint i) (nextPoint i) ≠ toward (thisPoint i) (prevPoint i) := by
        intro h
        exact hin (hout.trans h)
      have hval : Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind =
          some (Tile.Construction.Passes.Lift.Lift1J.LL.guide
              (Tile.Construction.Passes.Lift.Lft1Guide.outgoing i)) := by
        simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hout, hne]
      rw [hval, Option.map_some, Option.some.injEq] at hpt
      have hinl : Tile.Construction.Passes.Lift.Lift1J.inLab en =
          Tile.Construction.Passes.Lift.Lift1J.LL.guide
              (Tile.Construction.Passes.Lift.Lft1Guide.outgoing i) :=
        inLab_of_spell_guide en hen _ hpt
      have hind := entry_ind j p b en hen (by rw [hinl]; rfl)
      rw [hinl, hout] at hind
      simp only [Tile.Construction.Passes.Lift.Lift1J.dirF] at hind
      by_cases hi : i.val + 1 < 63
      · rw [guideInDir_outgoing i hi] at hind
        have hopp := guide_adjacent_opposite i hi
        rw [hind] at hopp
        exact absurd hopp (Direction.opposite_ne_self _)
      · have hout' : Tile.Construction.Passes.Lift.Lft1Guide.outgoing i =
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork := by
          simp [Tile.Construction.Passes.Lift.Lft1Guide.outgoing, hi]
        rw [hout'] at hind
        simp only [Tile.Construction.Passes.Lift.Lift1J.guideInDir] at hind
        have hval : i.val = 62 := by omega
        have h62 : i = (⟨62, by decide⟩ : Fin 63) := Fin.ext (by simpa using hval)
        rw [h62] at hind
        exact absurd hind guide_last_toward
    · rw [show Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind = none from by
        simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hin, hout]] at hpt
      cases hpt

theorem dirF_key (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Lift.Lift1J.dirF (key l) =
    Tile.Construction.Passes.Lift.Lift1J.dirF l := by
  cases l <;> rfl

theorem isPriv_of_key_eq {a b : Tile.Construction.Passes.Lift.Lift1J.LL} (h : key a = key b) :
    Tile.Construction.Passes.Lift.Lift1J.isPriv a = Tile.Construction.Passes.Lift.Lift1J.isPriv
        b := by
  rw [← isPriv_key a, ← isPriv_key b, h]

/-- The `lo … 3` spelling forces level 3. -/
theorem spellN_eq_lo3 {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
    (h : Tile.Construction.Passes.Tdn.StructJ.spellN j p b l =
        Tile.Construction.Passes.Tdn.Core.lo j p 3) :
    ∃ nxt, l = Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt 3 := by
  have htag : Tile.Construction.Passes.Tdn.StructJ.tag j p b l =
      Tile.Construction.Passes.Tdn.StructJ.GLab.rdr j p (.lo false 3) := by
    have hsp : Tile.Construction.Passes.Tdn.StructJ.spellG
        (Tile.Construction.Passes.Tdn.StructJ.tag j p b l) =
        Tile.Construction.Passes.Tdn.StructJ.spellG (Tile.Construction.Passes.Tdn.StructJ.tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3)) := by
      rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b l,
        Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3), h]
      rfl
    exact Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ (tag_canon_nonpriv hp) rfl hsp
  match l with
  | .lo nxt n =>
      refine ⟨nxt, ?_⟩
      have h' := htag
      simp only [Tile.Construction.Passes.Tdn.StructJ.tag] at h'
      injection h' with _ _ h2
      injection h2 with _ h3
      rw [h3]
  | .ln e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .bi => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .cp => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .branch v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .q v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .d v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .sa v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .store e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .northPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .evenJog e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .evenDrop e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .oddRepair k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .returnPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .bridge k o => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .guide g => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .reset => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .shear l k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag
  | .missing => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at htag

/-- A station label tagged as a reader `lo` label is a `lo` label of that level. -/
theorem tag_lo {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL} {nxt : Bool}
    {n : Nat}
    (h : Tile.Construction.Passes.Tdn.StructJ.tag j p b l =
        Tile.Construction.Passes.Tdn.StructJ.GLab.rdr j p (.lo nxt n)) :
    ∃ nxt', l = Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt' n := by
  match l with
  | .lo nxt' n' =>
      refine ⟨nxt', ?_⟩
      have h' := h
      simp only [Tile.Construction.Passes.Tdn.StructJ.tag] at h'
      injection h' with _ _ h2
      injection h2 with _ h3
      rw [h3]
  | .ln e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bi => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .cp => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .branch v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .q v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .d v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .sa v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .store e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .northPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenJog e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenDrop e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .oddRepair k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .returnPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bridge k o => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .guide g => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .reset => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .shear l k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .missing => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h

/-- A station label tagged as the reset is the reset. -/
theorem tag_reset {j : Pass} {p b : Bool} {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : Tile.Construction.Passes.Tdn.StructJ.tag j p b l =
        Tile.Construction.Passes.Tdn.StructJ.GLab.rdr j p .reset) : l = .reset := by
  match l with
  | .reset => rfl
  | .lo nxt n => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .ln e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bi => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .cp => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .branch v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .q v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .d v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .sa v => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .store e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .northPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenJog e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .evenDrop e => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .oddRepair k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .returnPath k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .bridge k o => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .guide g => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .shear l k => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h
  | .missing => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at h

theorem forkTileL_xm :
    Tile.Construction.Passes.Lift.Lift1J.forkTileL Tile.Checker.TreeStock.xm =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.guide
          Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork) := rfl

theorem forkTileL_zp :
    Tile.Construction.Passes.Lift.Lift1J.forkTileL Tile.Checker.TreeStock.zp =
        some (Tile.Construction.Passes.Lift.Lift1J.LL.lo true 3) := rfl

theorem forkTileL_yp :
    Tile.Construction.Passes.Lift.Lift1J.forkTileL Tile.Checker.TreeStock.yp =
        some Tile.Construction.Passes.Lift.Lift1J.LL.reset := rfl

/-- **The fork entry**: the fork tile receives its `.guide .fork` label on `xm`. -/
theorem fork_entry (j : Pass) (p b : Bool) :
    ∃ n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
      Tile.Construction.Passes.Lift.Lift1J.inLab n = Tile.Construction.Passes.Lift.Lift1J.LL.guide
          Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork := by
  have hm : ((pos 31 1 0 : Position 3), Tile.Construction.Passes.Lift.Lift1J.forkTileL) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    unfold Tile.Construction.Passes.Tdn.StructJ.stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := Tile.Construction.Passes.Tdn.StationOrient.stationN_ent j p b _ hm
  refine ⟨en, hen, ?_⟩
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en hen).1
  have hpt : (Tile.Construction.Passes.Lift.Lift1J.forkTileL en.ind).map
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b) =
      some (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    have h1 := congrFun hen' en.ind
    simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel] at h1
    rw [h1, hface]
    rfl
  have htag_of {l₀ : Tile.Construction.Passes.Lift.Lift1J.LL}
      (hp₀ : Tile.Construction.Passes.Lift.Lift1J.isPriv l₀ = false)
      (h : Tile.Construction.Passes.Tdn.StructJ.spellN j p b l₀ =
          Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) :
      Tile.Construction.Passes.Tdn.StructJ.tag j p b l₀ =
          Tile.Construction.Passes.Tdn.StructJ.tag j p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en) := by
    have hsp : Tile.Construction.Passes.Tdn.StructJ.spellG
        (Tile.Construction.Passes.Tdn.StructJ.tag j p b l₀) =
        Tile.Construction.Passes.Tdn.StructJ.spellG (Tile.Construction.Passes.Tdn.StructJ.tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
      rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b l₀,
        Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b
            (Tile.Construction.Passes.Lift.Lift1J.inLab en), h]
    exact Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ (tag_canon_nonpriv hp₀)
        (tag_canon_priv en hen) hsp
  by_cases hxm : en.ind = Tile.Checker.TreeStock.xm
  · have hval : Tile.Construction.Passes.Lift.Lift1J.forkTileL en.ind =
        some (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork) := by
      rw [hxm]; exact forkTileL_xm
    rw [hval, Option.map_some, Option.some.injEq] at hpt
    exact inLab_of_spell_guide en hen _ hpt
  · by_cases hzp : en.ind = Tile.Checker.TreeStock.zp
    · have hval : Tile.Construction.Passes.Lift.Lift1J.forkTileL en.ind =
        some (Tile.Construction.Passes.Lift.Lift1J.LL.lo true 3) := by
        rw [hzp]; exact forkTileL_zp
      rw [hval, Option.map_some, Option.some.injEq] at hpt
      obtain ⟨nxt', hnlab⟩ := tag_lo (htag_of (l₀ := Tile.Construction.Passes.Lift.Lift1J.LL.lo true
          3) rfl hpt).symm
      have hind := entry_ind j p b en hen (by rw [hnlab]; rfl)
      rw [hnlab, hzp,
        show Tile.Construction.Passes.Lift.Lift1J.dirF (Tile.Construction.Passes.Lift.Lift1J.LL.lo
            nxt' 3) = Tile.Checker.TreeStock.zm from rfl] at hind
      exact absurd hind (by decide : Tile.Checker.TreeStock.zp ≠ Tile.Checker.TreeStock.zm)
    · by_cases hyp : en.ind = Tile.Checker.TreeStock.yp
      · have hval : Tile.Construction.Passes.Lift.Lift1J.forkTileL en.ind =
          some Tile.Construction.Passes.Lift.Lift1J.LL.reset := by
          rw [hyp]; exact forkTileL_yp
        rw [hval, Option.map_some, Option.some.injEq] at hpt
        exact absurd (tag_reset (htag_of (l₀ := Tile.Construction.Passes.Lift.Lift1J.LL.reset) rfl
            hpt).symm)
          (Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_not_reset p b en
              hen)
      · exfalso
        have hne : Tile.Construction.Passes.Lift.Lift1J.forkTileL en.ind ≠ none := by
          intro hnone
          rw [hnone] at hpt
          cases hpt
        simp only [Tile.Construction.Passes.Lift.Lift1J.forkTileL] at hne
        rw [if_neg hxm, if_neg hzp, if_neg hyp] at hne
        exact hne rfl

/-- The station entry of a non-private, internal receiving label is the partner, on its input. -/
theorem station_child_src {j : Pass} {p b : Bool} {f : Fin 4}
    (n : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hn : n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hint : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.inLab n) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (Tile.Construction.Passes.Lift.Lift1J.inLab n))))
    {d : Direction 3}
    (hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f n.ind) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  have hu' := Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
      j p b n hn hint
    f u hu hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile j p b n) ∈
      starInventory.stock := by
    rw [← hu']; exact hu
  refine ⟨.station f j p b n hn hmem', hu'.symm, ?_⟩
  show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind
  exact hd'

/-- The station's non-private guide labels with a port `g ≠ .fork` are received by the guide
piece `i` with `incoming i = g`. -/
theorem guide_port_entry (j : Pass) (p b : Bool)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort)
    (hg : g ≠ Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork) :
    ∃ n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
        Tile.Construction.Passes.Lift.Lift1J.inLab n = Tile.Construction.Passes.Lift.Lift1J.LL.guide
        g := by
  cases g with
  | entrance =>
      simpa [Tile.Construction.Passes.Lift.Lft1Guide.incoming] using guide_entry j p b 0
  | edge k =>
      obtain ⟨n, hn, h⟩ := guide_entry j p b ⟨k.val + 1, by omega⟩
      refine ⟨n, hn, ?_⟩
      rw [h]
      have hin : Tile.Construction.Passes.Lift.Lft1Guide.incoming ⟨k.val + 1, by omega⟩ =
          Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge k := by
        simp only [Tile.Construction.Passes.Lift.Lft1Guide.incoming, Fin.val_mk]
        rw [if_neg (by omega : ¬ (k.val + 1 = 0))]
        exact congrArg _ (Fin.ext (by simp only [Fin.val_mk]; omega))
      rw [hin]
  | fork => exact absurd rfl hg

/-- **The guide child**: the guide piece (`forkTileL` for the fork port) is the partner, on its
input. -/
theorem station_guide_child_proof (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hdn : d =
        (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
        (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort)
    (hl : l = Tile.Construction.Passes.Lift.Lift1J.LL.guide g)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' := by
  obtain ⟨n, hn, hinl⟩ : ∃ n ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b,
      Tile.Construction.Passes.Lift.Lift1J.inLab n = Tile.Construction.Passes.Lift.Lift1J.LL.guide
          g := by
    by_cases hgf : g = Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork
    · rw [hgf]; exact fork_entry j p b
    · exact guide_port_entry j p b g hgf
  have hspell : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) =
      Tile.Construction.Passes.Tdn.StructJ.spellN j p b l := by rw [hinl, hl]
  have hkey : key (Tile.Construction.Passes.Lift.Lift1J.inLab n) = key l := by rw [hinl, hl]
  have hnp : Tile.Construction.Passes.Lift.Lift1J.isPriv
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) = false := by
    rw [isPriv_of_key_eq hkey, hp]
  have hnd : n.ind = Tile.Construction.Passes.Lift.Lift1J.dirF
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) := entry_ind j p b n hn hnp
  have hdir : Tile.Construction.Passes.Lift.Lift1J.dirF
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) = Tile.Construction.Passes.Lift.Lift1J.dirF
      l := by
    rw [← dirF_key (Tile.Construction.Passes.Lift.Lift1J.inLab n), ← dirF_key l, hkey]
  have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, ← hdir, ← hnd]
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (Tile.Construction.Passes.Lift.Lift1J.inLab n))) := by
    rw [← hd', hspell]
    exact hY
  have hgne : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
      (Tile.Construction.Passes.Lift.Lift1J.inLab n) ≠ Tile.Construction.Passes.Tdn.Core.lo j p
      3 := by
    intro h
    have h2 : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide g) =
        Tile.Construction.Passes.Tdn.Core.lo j p 3 := by
      rw [← hl, ← hspell]
      exact h
    exact absurd (spellN_eq_lo3 (l := Tile.Construction.Passes.Lift.Lift1J.LL.guide g) rfl h2)
      (by rintro ⟨nxt, hlo⟩; cases hlo)
  exact station_child_src n hn hgne hu hface hd'

end Tile.Construction.Orientation.Tdn



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Tdn in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.State in
open Tile.Construction.Labels.Inventory (Fam) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Labels.Inventory (r5Inventory) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel) in
open Tile.Construction.Seed.ClosureZLabels (ZLabel) in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.ProbeTailFSourceExclusion in
open Tile.Construction.Family.ProbeTailFSourceTransport in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward) in
theorem solution :
    ∀ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hdn : d =
        (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
        (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort)
    (hl : l = Tile.Construction.Passes.Lift.Lift1J.LL.guide g)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b l))),
    ∃ s' : Src, tileRaw s' = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input s' :=
  @Tile.Construction.Orientation.Tdn.station_guide_child_proof
end
