-- Prove2me | solution 1 for Tile.Construction.Orientation.Tdn.hinOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T01:34:30.44937+00:00
-- url     : https://prove2.me/submissions/32a023b3-266c-416d-ae66-d9294a86d92e

import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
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
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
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
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
set_option linter.constructorNameAsVariable false

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

end Tile.Construction.Seed.ColumnsTdn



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

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

end Tile.Construction.Prefix.EvenSourceLabels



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

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

end Z10B

/-- The frame-`j` launch spelled by `Tile.Construction.Family.F0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

end Tile.Construction.Prefix.ReaderCensus



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN dirG_tag_nonpriv stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem in_some (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    (strTile j p b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesN p b).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all nodup_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem inLabR_inj {en en' : EntR} (hen : en ∈ allE) (hen' : en' ∈ allE)
    (h : inLabR en = inLabR en') : en = en' :=
  List.inj_on_of_nodup_map nodup_all hen hen' h

theorem in_some (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    (rTile j p en en.ind).isSome = true := by
  change ((en.t en.ind).map (spellT j p)).isSome = true
  rw [Option.isSome_map]
  exact (faces_all en hen).1

end Tile.Construction.Passes.Tdn.RouteOrient



end

-- source: Tile.Construction.Orientation.ResidueGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.ResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

open Tile.Construction.Orientation.Cone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rw [Tile.Construction.Seed.Inventory.runtimeLabel, hname]
  exact Tile.Construction.Prefix.ReaderCensus.render_tgt k

end Tile.Construction.Orientation.ResidueGate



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

theorem station_input (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile j p b en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply, strTile,
      relabel,
    inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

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

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en∈allE :=
  List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en ∈ allE :=
  Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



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

theorem tileRaw_station (f : Fin 4) (j : Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem :
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) ∈ starInventory.stock) :
    tileRaw (.station f j p b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j p
          b en) := rfl

theorem tileRaw_route (f : Fin 4) (j : Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j
        p en) ∈ starInventory.stock) :
    tileRaw (.route f j p en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
          en) := rfl

theorem input_station (f : Fin 4) (j : Pass) (p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem :
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) ∈ starInventory.stock) :
    input (.station f j p b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_route (f : Fin 4) (j : Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j
        p en) ∈ starInventory.stock) :
    input (.route f j p en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem rot_zp (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zp = zp := by
  fin_cases f <;> rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j p b en hen hm => by
      rw [tileRaw_station f j p b en hen hm, input_station f j p b en hen hm, frozen_isSome]
      exact Tile.Construction.Passes.Tdn.StationOrient.in_some j p b en hen
  | .route f j p en hen hm => by
      rw [tileRaw_route f j p en hen hm, input_route f j p en hen hm, frozen_isSome]
      exact Tile.Construction.Passes.Tdn.RouteOrient.in_some j p en
          (Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen)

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

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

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

/-- A character at a position fixed inside a literal prefix. -/
theorem char_of_prefix {pfx x : String} (hp : pfx.toList <+: x.toList) {i : Nat} {c : Char}
    (hi : i < pfx.toList.length) (hc : pfx.toList[i]? = some c) : x.toList[i]? = some c := by
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left (by rwa [String.length_toList]), hc]

theorem portLabel_char0 : (Tile.Construction.Labels.DRPString.portLabel).toList[0]? = some 'c' := by
    decide

theorem portLabel_char7 : (Tile.Construction.Labels.DRPString.portLabel).toList[7]? = some 'n' := by
    decide

theorem portLabel_char26 : (Tile.Construction.Labels.DRPString.portLabel).toList[26]? =
    some 'l' := by decide

/-- `x` differs from the port label at a position that no frame suffix can reach. -/
theorem not_portP_of_char {x : String} {i : Nat} {c c' : Char} (hx : x.toList[i]? = some c)
    (hp : (Tile.Construction.Labels.DRPString.portLabel).toList[i]? = some c') (hc : c' ≠ c) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
        (Tile.Construction.Frames.Frozen.label f x) := by
  intro f hport
  obtain ⟨k, hk⟩ := hport
  rw [Tile.Construction.Orientation.ResidueGate.port_eq k] at hk
  have hxl : i < x.toList.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  have hpl : i < Tile.Construction.Labels.DRPString.portLabel.toList.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at hp
    cases hp
  have hl : (Tile.Construction.Frames.Frozen.label f x).toList[i]? = some c := by
    rw [Tile.Construction.Frames.Frozen.label, String.toList_append,
      List.getElem?_append_left (by rwa [String.length_toList]), hx]
  have hr : (Tile.Construction.Frames.Frozen.label k
      Tile.Construction.Labels.DRPString.portLabel).toList[i]? = some c' := by
    rw [Tile.Construction.Frames.Frozen.label, String.toList_append,
      List.getElem?_append_left (by rwa [String.length_toList]), hp]
  rw [hk] at hl
  rw [hr] at hl
  exact hc (Option.some.inj hl)

theorem pfx_bi (j : Pass) (p b : Bool) :
    ("c43-r1-north[north17[base,bi" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          Tile.Construction.Passes.Lift.Lift1J.LL.bi).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.localLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_store (j : Pass) (p b : Bool)
    (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    ("c43-r1-north[north17[base,store" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.store e)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_np (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,np" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.northPath k)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_jog (j : Pass) (p b : Bool) (e : Fin 2) :
    ("c43-r1-north[north17[base,even-jog" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.evenJog e)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_drop (j : Pass) (p b : Bool) (e : Fin 2) :
    ("c43-r1-north[north17[base,even-drop" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.evenDrop e)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_repair (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,odd-repair" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.oddRepair k)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_return (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,return" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.returnPath k)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
    Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
        Tile.Construction.Passes.Tdn.Core.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_bridge (j : Pass) (p b : Bool) (k : Fin 2) (o : Bool) :
    ("c43-r1-north[north17[bridge" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.bridge k o)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase,
      Tile.Construction.Passes.Tdn.Station.bridgeLab]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_guide_in (j : Pass) (p b : Bool) :
    ("c43-r1-g" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.entrance)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_guide_edge (j : Pass) (p b : Bool) (i : Fin 62) :
    ("c43-r1-e" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            (Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge i))).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideEdge]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_guide_fork (j : Pass) (p b : Bool) :
    ("c43-r1-g" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideFork]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_shearN (j : Pass) (p b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) (k : Nat) :
    ("c43-r1-s" : String).toList <+:
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.shear l k)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
      Tile.Construction.Passes.Tdn.Core.shearSpelling]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem spellN_bi_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          Tile.Construction.Passes.Lift.Lift1J.LL.bi)) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'b') (pfx_bi j p b) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_store_sep (j : Pass) (p b : Bool) (e :
    Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.store e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 's') (pfx_store j p b e) (by decide)
      (by decide))
    portLabel_char26 (by decide)

theorem spellN_np_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.northPath k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'n') (pfx_np j p b k) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_jog_sep (j : Pass) (p b : Bool) (e : Fin 2) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.evenJog e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_jog j p b e) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_drop_sep (j : Pass) (p b : Bool) (e : Fin 2) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.evenDrop e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_drop j p b e) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_repair_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.oddRepair k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'o') (pfx_repair j p b k) (by decide)
      (by decide))
    portLabel_char26 (by decide)

theorem spellN_return_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.returnPath k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'r') (pfx_return j p b k) (by decide)
      (by decide))
    portLabel_char26 (by decide)

theorem spellN_bridge_sep (j : Pass) (p b : Bool) (k : Fin 2) (o : Bool) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.bridge k o))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_bridge j p b k o) (by decide)
      (by decide))
    portLabel_char26 (by decide)

theorem spellN_guide_in_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.entrance))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'g') (pfx_guide_in j p b) (by decide)
      (by decide))
    portLabel_char7 (by decide)

theorem spellN_guide_edge_sep (j : Pass) (p b : Bool) (i : Fin 62) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            (Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge i)))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'e') (pfx_guide_edge j p b i) (by decide)
      (by decide))
    portLabel_char7 (by decide)

theorem spellN_guide_fork_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
        (Tile.Construction.Passes.Lift.Lift1J.LL.guide
            Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'g') (pfx_guide_fork j p b) (by decide)
      (by decide))
    portLabel_char7 (by decide)

theorem spellN_shear_sep (j : Pass) (p b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (k : Nat) :
    ∀ f : Fin 4, ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.LL.shear l k))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 's') (pfx_shearN j p b l k) (by decide)
      (by decide))
    portLabel_char7 (by decide)

/-- **No station input label is a seed port label.** -/
theorem spellN_sep (j : Pass) (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hz : en.ind = Tile.Checker.TreeStock.zp) (f : Fin 4) :
    ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en))) := by
  by_cases hp : Tile.Construction.Passes.Lift.Lift1J.isPriv
      (Tile.Construction.Passes.Lift.Lift1J.inLab en) = true
  · cases h : Tile.Construction.Passes.Lift.Lift1J.inLab en with
    | store e => exact spellN_store_sep j p b e f
    | northPath k => exact spellN_np_sep j p b k f
    | evenJog e => exact spellN_jog_sep j p b e f
    | evenDrop e => exact spellN_drop_sep j p b e f
    | oddRepair k => exact spellN_repair_sep j p b k f
    | returnPath k => exact spellN_return_sep j p b k f
    | bridge k o => exact spellN_bridge_sep j p b k o f
    | shear l k => exact spellN_shear_sep j p b l k f
    | missing =>
        exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.StructJ.spellN j p b
            Tile.Construction.Passes.Lift.Lift1J.LL.missing)
          (i := 0) (c := '<') (by
            have hmiss : Tile.Construction.Passes.Tdn.StructJ.spellN j p b
                Tile.Construction.Passes.Lift.Lift1J.LL.missing = "<missing-crossing>" := rfl
            rw [hmiss]; decide) portLabel_char0 (by decide) f
    | lo nxt n =>
        rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | ln e => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | bi => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | cp => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | branch v =>
        rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | q v => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | d v => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | sa v => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | guide g => rw [h] at hp; exact absurd hp (by simp
                                                    [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | reset => rw [h] at hp; exact absurd hp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
  · have hnp : Tile.Construction.Passes.Lift.Lift1J.isPriv
      (Tile.Construction.Passes.Lift.Lift1J.inLab en) = false := by
      cases h : Tile.Construction.Passes.Lift.Lift1J.isPriv
          (Tile.Construction.Passes.Lift.Lift1J.inLab en) <;> simp_all
    have hind := entry_ind j p b en hen hnp
    rw [hz] at hind
    cases h : Tile.Construction.Passes.Lift.Lift1J.inLab en with
    | bi => exact spellN_bi_sep j p b f
    | guide g =>
        cases g with
        | entrance => exact spellN_guide_in_sep j p b f
        | edge i => exact spellN_guide_edge_sep j p b i f
        | fork => exact spellN_guide_fork_sep j p b f
    | lo nxt n => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; split_ifs
                    at hind <;> exact absurd hind (by decide)
    | ln e => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; exact absurd hind
                (by decide)
    | cp => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; exact absurd hind (by decide)
    | branch v => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; split_ifs
                    at hind <;> exact absurd hind (by decide)
    | q v => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; exact absurd hind
                (by decide)
    | d v => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; split_ifs
                at hind <;> exact absurd hind (by decide)
    | sa v => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; exact absurd hind
                (by decide)
    | reset => rw [h, Tile.Construction.Passes.Lift.Lift1J.dirF] at hind; exact absurd hind
                (by decide)
    | store e =>
        rw [h] at hnp; exact absurd hnp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | northPath k => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | evenJog e => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | evenDrop e => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | oddRepair k => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | returnPath k => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | bridge k o => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | shear l k => rw [h] at hnp; exact absurd hnp (by
        simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])
    | missing =>
        rw [h] at hnp; exact absurd hnp (by simp [Tile.Construction.Passes.Lift.Lift1J.isPriv])

theorem pfx_edge (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.tailEdge i)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_edgeL (j : Pass) (p : Bool) (f : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.lowerEdge f i)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.lowerEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_edgeW (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westEdge i)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.westEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_edgeH (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.headEdge i)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_tailFork (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.tailFork).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.tailFork, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_lowerStart (j : Pass) (p : Bool) (f : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.lowerStart f)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_westIn (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westIn).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT, Tile.Construction.Passes.Tdn.Route.westIn,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_westArrive (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westArrive).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_upperStart (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.upperStart).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Route.upperStart, Tile.Construction.Passes.Tdn.Route.routeLabel,
    Tile.Construction.Passes.Tdn.Route.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_resetT (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.resetStart).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Core.resetStart]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

theorem pfx_shearT (j : Pass) (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (k : Nat) :
    ("c43-r1-s" : String).toList <+:
      (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.shear l k)).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Core.shearSpelling]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Tile.Construction.Prefix.EvenSourceLabels.prefix_append_str | (decide))

/-- No actual route entry sits at the launch stand-in's cell. -/
theorem actualE_cellOK :
    (Tile.Construction.Passes.Tdn.RouteReceiving.actualE.map
        Tile.Construction.Passes.Tdn.RouteJ.EntR.c).all
      (fun q => decide (q ≠ (-1, 18, -6))) = true := by
  decide +kernel

theorem actualE_cell_ne {en : Tile.Construction.Passes.Tdn.RouteJ.EntR}
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE) : en.c ≠ (-1, 18, -6) :=
  of_decide_eq_true (List.all_eq_true.mp actualE_cellOK en.c (List.mem_map_of_mem hen))

/-- **No actual route input label is a seed port label.** -/
theorem spellT_sep (j : Pass) (p : Bool) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE) (f : Fin 4) :
    ¬ Tile.Construction.Seed.RootedNative.portP
      (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
  have hlaunch : Tile.Construction.Passes.Tdn.RouteJ.inLabR en ≠
      Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch := by
    intro h
    have hlu : Tile.Construction.Passes.Tdn.RouteJ.inLabR Tile.Construction.Passes.Tdn.RouteJ.luE =
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch := rfl
    have hmem : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE :=
        Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen
    have := Tile.Construction.Passes.Tdn.RouteOrient.inLabR_inj hmem
        Tile.Construction.Passes.Tdn.RouteJ.luE_mem (h.trans hlu.symm)
    have hc := congrArg Tile.Construction.Passes.Tdn.RouteJ.EntR.c this
    have hcell : Tile.Construction.Passes.Tdn.RouteJ.luE.c = (-1, 18, -6) := rfl
    rw [hcell] at hc
    exact actualE_cell_ne (en := en) hen hc
  cases h : Tile.Construction.Passes.Tdn.RouteJ.inLabR en with
  | tailEdge i => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.tailEdge i))
                      (char_of_prefix (i := 7) (c := 'e') (pfx_edge j p i) (by decide) (by decide))
                      portLabel_char7 (by decide) f
  | lowerEdge g i => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.lowerEdge g i))
                      (char_of_prefix (i := 7) (c := 'e') (pfx_edgeL j p g i) (by decide)
                      (by decide)) portLabel_char7 (by decide) f
  | westEdge i => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westEdge i))
                      (char_of_prefix (i := 7) (c := 'e') (pfx_edgeW j p i) (by decide) (by decide))
                      portLabel_char7 (by decide) f
  | headEdge i => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.headEdge i))
                      (char_of_prefix (i := 7) (c := 'e') (pfx_edgeH j p i) (by decide) (by decide))
                      portLabel_char7 (by decide) f
  | tailFork => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                  Tile.Construction.Passes.Lift.Lift1RouteJ.LR.tailFork)
                  (char_of_prefix (i := 7) (c := 'r') (pfx_tailFork j p) (by decide) (by decide))
                  portLabel_char7 (by decide) f
  | lowerStart g => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.lowerStart g))
                      (char_of_prefix (i := 7) (c := 'r') (pfx_lowerStart j p g) (by decide)
                      (by decide)) portLabel_char7 (by decide) f
  | westIn => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                  Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westIn)
                  (char_of_prefix (i := 7) (c := 'r') (pfx_westIn j p) (by decide) (by decide))
                  portLabel_char7 (by decide) f
  | westArrive => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      Tile.Construction.Passes.Lift.Lift1RouteJ.LR.westArrive)
                      (char_of_prefix (i := 7) (c := 'r') (pfx_westArrive j p) (by decide)
                      (by decide)) portLabel_char7 (by decide) f
  | upperStart => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      Tile.Construction.Passes.Lift.Lift1RouteJ.LR.upperStart)
                      (char_of_prefix (i := 7) (c := 'r') (pfx_upperStart j p) (by decide)
                      (by decide)) portLabel_char7 (by decide) f
  | resetStart => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                      Tile.Construction.Passes.Lift.Lift1RouteJ.LR.resetStart)
                      (char_of_prefix (i := 7) (c := 'r') (pfx_resetT j p) (by decide) (by decide))
                      portLabel_char7 (by decide) f
  | shear l k => exact not_portP_of_char (x := Tile.Construction.Passes.Tdn.RouteJ.spellT j p
                  (Tile.Construction.Passes.Lift.Lift1RouteJ.LR.shear l k))
                  (char_of_prefix (i := 7) (c := 's') (pfx_shearT j p l k) (by decide) (by decide))
                  portLabel_char7 (by decide) f
  | launch => exact absurd h hlaunch
  | missing =>
      have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en
          (Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen)
      rw [h] at hs
      exact absurd hs (by simp [Tile.Construction.Passes.Lift.SpellFaithful.Shallow])

theorem rot_symm_zp (f : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        Tile.Checker.TreeStock.zp =
      Tile.Checker.TreeStock.zp := by
  conv_lhs => rw [← rot_zp f, Tile.Construction.Travel.TrvStationOrient.rot]
  exact Equiv.symm_apply_apply _ _

theorem rot_zp_fibre (f : Fin 4) {d : Direction 3}
    (h : Tile.Construction.Travel.TrvStationOrient.rot f d = Tile.Checker.TreeStock.zp) :
    d = Tile.Checker.TreeStock.zp := by
  have h' := congrArg (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val)).symm h
  rwa [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply, rot_symm_zp] at h'

/-- **No block source has a seed port label on its input face.** -/
theorem hinOK_proof : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .station f j p b en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      have hrot : Tile.Construction.Travel.TrvStationOrient.rot f en.ind =
          Tile.Checker.TreeStock.zp := by
        rw [← input_station f j p b en hen hmem]
        exact hz
      have hzp : en.ind = Tile.Checker.TreeStock.zp := rot_zp_fibre f hrot
      have hface : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Tdn.StationOrient.strTile j p b en)
          (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
          some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN
              j p b (Tile.Construction.Passes.Lift.Lift1J.inLab en))) :=
        Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_input j p b en hen f
      have hl' :
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
          j p b en)
          (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) = some l := by
        rw [hrot]
        exact hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.StructJ.spellN j p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) :=
        (Option.some.inj (hface.symm.trans hl')).symm
      rw [hlab] at hport
      exact spellN_sep j p b en hen hzp f hport
  | .route f j p en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      have hrot : Tile.Construction.Travel.TrvStationOrient.rot f en.ind =
          Tile.Checker.TreeStock.zp := by
        rw [← input_route f j p en hen hmem]
        exact hz
      have hin : (en.t en.ind).isSome = true :=
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
            (Tile.Construction.Passes.Tdn.RouteReceiving.actual_all en hen)).1
      have hface : tileRaw (.route f j p en hen hmem) (Tile.Construction.Travel.TrvStationOrient.rot
          f en.ind) =
          some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT
              j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
        rw [tileRaw_route f j p en hen hmem, frozen_face]
        simp only [Tile.Construction.Passes.Tdn.RouteOrient.rTile,
            Tile.Construction.Passes.Lift.Lift1J.relabel,
            Tile.Construction.Passes.Tdn.RouteJ.inFaceR en hin]
        rfl
      have hl' : tileRaw (.route f j p en hen hmem) (Tile.Construction.Travel.TrvStationOrient.rot f
          en.ind) =
          some l := by
        rw [hrot]
        exact hl
      have hlab' : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)) :=
        (Option.some.inj (hface.symm.trans hl')).symm
      rw [hlab'] at hport
      exact spellT_sep j p en hen f hport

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
    ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  @Tile.Construction.Orientation.Tdn.hinOK_proof
end
