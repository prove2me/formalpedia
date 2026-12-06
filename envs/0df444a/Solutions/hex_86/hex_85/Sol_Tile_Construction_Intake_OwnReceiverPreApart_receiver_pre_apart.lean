-- Prove2me | solution 1 for Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T01:13:34.523039+00:00
-- url     : https://prove2.me/submissions/95693144-3512-4da5-8a88-916e9e7e1f6a

import Definitions.hex_5f.hex_cd.Def_Tile_Construction_Prefix_StationCellBounds
import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Theorems.hex_18.hex_7a.Thm_Tile_Construction_Intake_OwnIntakeCd_q6_piece_geom
import Theorems.hex_6d.hex_cc.Thm_Tile_Construction_Arm_OwnReceiverApart_arm_ne_role
import Theorems.hex_a0.hex_71.Thm_Tile_Construction_Intake_DeliveryOwnReceiverApart_delivery_ne_losing
import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_d2.hex_8c.Thm_Tile_Construction_Select_OwnClearance_station_ne_receiver
import Theorems.hex_1f.hex_57.Thm_Tile_Construction_Intake_DeliveryOwnReceiverApart_trunk_lane
import Mathlib.Tactic
import Aesop.Search.Queue
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.Bool
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Nat.Lemmas
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Batteries.Data.Fin.Lemmas
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Option.NAry
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- The bounds of every source segment. -/
theorem segBounds_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 25 ∧
      -98 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ∧
      ∀ c ∈ offCells, boxOff (Tile.Geometry.Segments.firstStep ab.1 ab.2) ab.2 c = true := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩

/-- Every source segment lies at depth `z ≤ -3` or at height `y ≤ 12`, and at height
`y ≥ 1`. -/
theorem segLow_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    (max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 ≤ -3 ∨
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 12) ∧
      1 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact hs.2

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.StationCellBounds
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.PathGeometry (firstStep axisSegment_inHalfBox polyline_drop_one_eq_pairSegments)

theorem fits_pos {x y z : ℤ} (h : Fits x y z) : CellFits (pos x y z) := h

theorem fits_northShift {y a b c : ℤ} (h : Fits a (b + if y ≤ b then 1 else 0) c) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift y (pos a b c)) := h

theorem fits_point {q : Pt} (h : Fits q.1 q.2.1 q.2.2) : CellFits (pos q.1 q.2.1 q.2.2) :=
  fits_pos h

theorem allFits_append {A B : List (Position 3)} (hA : AllFits A) (hB : AllFits B) :
    AllFits (A ++ B) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hA u hu
  · exact hB u hu

theorem allFits_ite {c : Prop} [Decidable c] {A : List (Position 3)} (hA : AllFits A) :
    AllFits (if c then A else []) := by
  split
  · exact hA
  · intro u hu
    simp at hu

theorem allFits_singleton {u : Position 3} (h : CellFits u) : AllFits [u] := by
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  exact h

/-- A cell of a half-open source segment fits when the box from its first step to its end does. -/
theorem fits_of_segment {a b q : Pt} (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b)
    (h : boxFitsB (firstStep a b) b = true) : Fits q.1 q.2.1 q.2.2 := by
  have hr := axisSegment_inHalfBox a b q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox] at hr
  simp only [boxFitsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize firstStep a b = f at hr h
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hr
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold Fits
  refine ⟨by omega, by omega, by omega, fun ha hb => ?_, fun ha => ?_, fun ha hb hc hd => ?_, ?_⟩
  · rcases h3 with (h3 | h3) | ⟨h3, h3'⟩ <;> omega
  · rcases h4 with h4 | h4 <;> omega
  · rcases h5 with (((h5 | h5) | h5) | h5) | ⟨⟨h5, h5'⟩, h5''⟩ <;> omega
  · rintro ⟨hy, hz⟩
    rcases h6 with ((h6 | h6) | h6) | h6 <;> omega

/-- The guide cells after LO are the half-open segments of its source corners. -/
theorem guide_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.guideCorners.zip
      Tile.Construction.Prefix.PathGeometry.guideCorners.tail, boxFitsB (firstStep ab.1 ab.2) ab.2 =
          true := by
    decide
  have hg : Tile.Construction.Prefix.Guide.guidePoints = (7, 1, 0) ::
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 := rfl
  rw [hg, List.mem_cons] at hq
  rcases hq with rfl | hq
  · change Fits 7 1 0
    unfold Fits
    omega
  · have hd : Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
        (Tile.Construction.Prefix.PathGeometry.guideCorners.zip
          Tile.Construction.Prefix.PathGeometry.guideCorners.tail).flatMap
            (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) :=
      polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.PathGeometry.guideCorners
    rw [hd] at hq
    obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
    exact fits_of_segment hq (hb ab hab)

/-- The marker cells are the half-open segments of its source corners after LO. -/
theorem marker_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail,
      boxFitsB (firstStep ab.1 ab.2) ab.2 = true := by
    decide
  have hm : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
    rw [← polyline_drop_one_eq_pairSegments]
    rfl
  rw [hm] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  exact fits_of_segment hq (hb ab hab)

/-- The eight BACKWRITE pieces are the half-open segments of the 79 source waypoints. -/
theorem backwrite_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The BACKWRITE cells fit, by the bounds of the source segments. -/
theorem backwrite_points_fit (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  rw [backwrite_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox,
    Tile.Construction.Prefix.PathGeometry.firstStep] at hr
  obtain ⟨hneg, -, hy25, -, -⟩ := Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab
  obtain ⟨hlow, hy1⟩ := Tile.Construction.Prefix.Backwrite.segLow_of_mem hab
  generalize Tile.Geometry.Segments.firstStep ab.1 ab.2 = f at hr hneg hy25 hlow hy1
  obtain ⟨hx0, hx1, hy0, hy1', hz0, hz1⟩ := hr
  unfold Fits
  rcases hlow with hl | hl <;> omega

theorem reader_fits (b : Bool) :
    AllFits (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) := by
  intro u hu
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  cases b <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact fits_pos (by unfold Fits; omega)

/-- A native store cell after the north shift. -/
theorem rawStore_fits (b w : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w) q) := by
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.rawStore, List.mem_append,
      List.mem_cons, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply fits_northShift
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · have hi := i.isLt
    cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Tile.Construction.Prefix.Store.northRunCount, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      unfold Fits <;> (try split_ifs) <;> omega
  all_goals
    cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Fits <;> omega

theorem store_fits (b w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.store b
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.store, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  have hraw := rawStore_fits b w q hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
    · exact hraw
  · simp only [List.mem_singleton] at hu
    subst hu
    exact hraw

/-- An entry of a run `List.range n` read as integers lies in `[0, n)`. -/
theorem castRange_bound {n : ℕ} {k : ℤ} (h : k ∈ ((List.range n : List ℕ) : List ℤ)) :
    0 ≤ k ∧ k < n := by
  simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton,
    List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- A point of the odd native return. -/
theorem oddReturn_fits (w : Bool) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    Fits q.1 (q.2.1 + if Tile.Construction.Prefix.Store.sourceStoreY w ≤ q.2.1 then 1 else 0)
        q.2.2 := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold Tile.Construction.Prefix.NativeReturn.oddReturnPoints at hq
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at hq hY ⊢
  simp only [List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;>
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;> omega

theorem returning_fits (w : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.returning w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.returning, List.mem_flatMap,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, hu⟩ := hu
  have hq : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w :=
    List.getElem_mem i.isLt
  have hfit := oddReturn_fits w _ hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fits_northShift hfit
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
  · simp only [List.mem_singleton] at hu
    subst hu
    exact fits_northShift hfit

/-- A point of the double store at height `y`. -/
theorem double_point (y : ℤ) (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.1 = y ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hq
  rcases hq with ((((⟨k, hk, rfl⟩ | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) <;>
    dsimp only <;> refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> omega

theorem double_fits (w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.double
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.double, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  have hq : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) :=
    List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := double_point _ _ hq
  apply fits_point
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = q
    at h1 h2 h3 h4 h5 ⊢
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at h3 hY
  unfold Fits
  omega

theorem marker_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.marker := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.marker, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (marker_points_fit _ (List.getElem_mem _))

theorem backwrite_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.backwrite := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, List.mem_map,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (backwrite_points_fit _ (List.getElem_mem _))

theorem guide_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.guide := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.guide, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (guide_points_fit _ (List.getElem_mem _))

/-- **Every cell of an odd station fits.** -/
theorem positions_fits (b w tail trigger : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  refine allFits_append (allFits_append (allFits_append (allFits_append (allFits_append
    (allFits_append (allFits_append (allFits_append (reader_fits b) (store_fits b w))
    (allFits_ite (double_fits w))) (returning_fits w)) (allFits_singleton ?_))
    (allFits_ite marker_fits)) (allFits_ite backwrite_fits)) guide_fits)
    (allFits_singleton (fits_pos (by unfold Fits; omega)))
  apply fits_northShift
  cases w <;>
    simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Fits <;> omega

/-- **Every cell of the seven odd station geometries fits.** -/
theorem qgeom_fits {g : ℕ} (hg : g < 7) : AllFits (Q6serGen.qgeom g) := by
  have h7 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false false false =
        Q6serGen.qgeom 0 := ordinary_geometry false false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true false false =
        Q6serGen.qgeom 1 := ordinary_geometry true true
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true false false false =
        Q6serGen.qgeom 2 := ordinary_geometry true false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false true false false =
        Q6serGen.qgeom 3 := ordinary_geometry false true
    rw [← h]; exact positions_fits _ _ _ _
  · rw [← trigger_geometry]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false true false =
        Q6serGen.qgeom 5 := tail_geometry false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true true false =
        Q6serGen.qgeom 6 := tail_geometry true
    rw [← h]; exact positions_fits _ _ _ _

/-- The coordinate facts of a cell of an odd station geometry. -/
theorem qgeom_cell {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) :
    Fits (u 0) (u 1) (u 2) :=
  qgeom_fits hg u hu

end Tile.Construction.Prefix.StationCellBounds



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Return.TemplateTurns
section

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT astopT binFork bcontT bstopT)

open Tile.Geometry.Segments (Pt polyline)

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1

theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1

theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1

theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1

theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1

theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1

theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Return.RetSep
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetSep

open Tile.Construction.Passes.Out.BtermLiftJ

/-- A cell of the return over `m + 1` stations (its head included), by piece. -/
theorem cell_cases (m : ℕ) (c : Pt) (h : c ∈ cellsM m ++ [headCell m]) :
    (∃ a ∈ G0, c = a + sh (m + 1)) ∨ (∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ a ∈ G1, c = a + sh k) ∨
      (∃ a ∈ G2, c = a + sh 0) := by
  simp only [cellsM, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | h | ⟨a, ha, rfl⟩) | rfl)
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · exact Or.inl ⟨a, by simp [G0, ha], rfl⟩
  · obtain ⟨j, h1, h2, a, ha, rfl⟩ := mem_segsC h
    exact Or.inr (Or.inl ⟨j, h1, h2, a, ha, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  · exact Or.inl ⟨(0, 2, 0), by simp [G0], by simp [headCell]⟩

end Tile.Construction.Return.RetSep



end

-- source: Tile.Construction.Probe.ScheduleIdx
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowLedger (resetScheduleAt)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Tile.Checker.TreeStock.Stock.decode, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, passKeys,
          List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin]
    simp [keyPos, Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The first component of a zipped pair comes from the first list. -/
theorem fst_mem_zip {α β : Type*} : ∀ (xs : List α) (ys : List β) (t : α × β),
    t ∈ xs.zip ys → t.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, t, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_zip xs ys t h)

/-- Every entry of a `passKeys` schedule comes from some station index `j`
below the word length and some (unspecified) automaton state and bit, via
the station's own template, shifted by `origin j`. The automaton state and
bit are existentially discharged because every bound used below holds
uniformly over the whole state/bit family. -/
theorem mem_passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word →
      ∃ j, j < word.length ∧ ∃ s' b, ∃ t ∈ template s' b, e = (addKey (origin j) t.1, t.2)
  | _, [], _, h => by simp [passKeys] at h
  | s, b :: rest, e, h => by
      simp only [passKeys, List.mem_append] at h
      rcases h with h | h
      · simp only [shiftEntries, List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨rest.length, by simp only [List.length_cons]; omega, s, b, t, ht, rfl⟩
      · obtain ⟨j, hj, s', b', t, ht, he⟩ := mem_passKeys step template origin (step s b) rest e h
        exact ⟨j, by simp only [List.length_cons]; omega, s', b', t, ht, he⟩

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Every probe-station key lies in the station slab of its source waypoints
(`Q6serGen.pgeom_slab`): local `x ∈ [-1, 31]`, `y ∈ [-1, 20]`, `z ∈ [0, 7]`. -/
theorem pgeomK_slab {g : Nat} {e} (he : e ∈ pgeomK g) :
    -1 ≤ e.1 ∧ e.1 ≤ 31 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 20 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 7 := by
  unfold pgeomK at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Tile.Construction.Prefix.Q6serGen.pgeom_slab hq

/-- Every probe-station geometry has local `x ∈ [-1, 31]` and local `z ≤ 7`. -/
theorem pgeomK_bound (g : Nat) :
    (pgeomK g).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ e.2.2 ≤ 7)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, -, -, -, h6⟩ := pgeomK_slab he
    exact decide_eq_true ⟨h1, h2, h6⟩

/-- Every entry of a probe pass has `z ≤ v.2.2 + 7` and `x` within the
row's own window below and `31` above the pass frame `v`. -/
theorem probePassIdx_bound (p : Parity) (v : Key) (s0 : PState) (word : List Bool)
    (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    e.1.2.2 ≤ v.2.2 + 7 ∧ v.1 - 32 * (word.length : ℤ) + 31 ≤ e.1.1 ∧ e.1.1 ≤ v.1 + 31 := by
  have he' : e ∈ passKeys (fun s b => (pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hz⟩ := hb
  simp only [addKey]
  refine ⟨by omega, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Chain.ProbeTailScheduleEntryPieces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset (colT)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry),
    e ∈ chainRouteIdx L ↔ ∃ part ∈ L, e ∈ chainPieceIdx part
  | [], e => by simp [chainRouteIdx]
  | part :: L, e => by
      rw [show chainRouteIdx (part :: L) = chainPieceIdx part ++ chainRouteIdx L from rfl,
        List.mem_append, mem_chainRouteIdx L e]
      constructor
      · rintro (h | ⟨q, hq, h⟩)
        · exact ⟨part, List.mem_cons_self, h⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rintro ⟨q, hq, h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl h
        · exact Or.inr ⟨q, hq, h⟩

theorem mem_entrySchedule : ∀ (C M : ℕ) (ds : List Bool) (kk : ℕ) (e : IdxEntry),
    e ∈ entryScheduleIdx C M ds kk ↔ e ∈ chainIdx C M ∨ ∃ k < kk, e ∈ roundIdx C M ds k
  | C, M, ds, 0, e => by simp [entryScheduleIdx]
  | C, M, ds, kk + 1, e => by
      rw [show entryScheduleIdx C M ds (kk + 1) =
          entryScheduleIdx C M ds kk ++ roundIdx C M ds kk from rfl,
        List.mem_append, mem_entrySchedule C M ds kk e]
      constructor
      · rintro ((h | ⟨k, hk, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inr ⟨kk, by omega, h⟩
      · rintro (h | ⟨k, hk, h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hkk : k = kk
          · subst hkk; exact Or.inr h
          · exact Or.inl (Or.inr ⟨k, by omega, h⟩)

theorem mem_complete (C M : ℕ) (ds : List Bool) (e : IdxEntry) :
    e ∈ completeScheduleIdx C M ds ↔
      e ∈ chainIdx C M ∨ (∃ k ≤ val ds, e ∈ rowIdx C M ds k) ∨
        ∃ k < val ds, e ∈ resetAbs C M ds k := by
  rw [completeScheduleIdx, List.mem_append, mem_entrySchedule]
  constructor
  · rintro ((h | ⟨k, hk, h⟩) | h)
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl ⟨k, hk.le, h⟩)
      · exact Or.inr (Or.inr ⟨k, hk, h⟩)
    · exact Or.inr (Or.inl ⟨val ds, le_rfl, h⟩)
  · rintro (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_ge k (val ds) with hlt | hge
      · exact Or.inl (Or.inr ⟨k, hlt, List.mem_append_left _ h⟩)
      · have : k = val ds := le_antisymm hk hge
        subst this
        exact Or.inr h
    · exact Or.inl (Or.inr ⟨k, hk, List.mem_append_right _ h⟩)

end Tile.Construction.Chain.ProbeTailScheduleEntryPieces



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Intake.LaneExtra
section

set_option autoImplicit false

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Intake.Lane

open Tile.Construction.Seed.LaneVacant

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

open Tile.Construction.Probe.Word (val probeWord rowWord)

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl

@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl

@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- Every chain route move sits at the key of a `chainIdx` entry. -/
theorem walk_key {C M : ℕ} {mv : PhysicalMove 3 Label} (h : mv ∈ walkMoves C M) :
    ∃ e ∈ chainIdx C M, keyPos mv.1 = e.1 := by
  have hb := congrArg (List.map Prod.fst) (chainRoute_bridge ((.P, (C : ℤ) + 2) ::
    (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))))
  simp only [List.map_map] at hb
  have hmem : keyPos mv.1 ∈ (route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Prod.fst ∘ moveKey) :=
    List.mem_map.mpr ⟨mv, h, rfl⟩
  rw [hb] at hmem
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
  exact ⟨e, he, hk.symm⟩

section Ret

open Tile.Construction.Return.WinnerReturnForced

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- A cell of a polyline lies in a box once the turning points do
(`Tile.Construction.Chain.TemplateBoxes.polyline_inReg`). -/
theorem inBox_of_poly {xl xh yl yh zl zh : ℤ} {xs : List Segments.Pt}
    (h : ∀ c ∈ xs, Segments.InReg xl xh yl yh zl zh c) {c : Cell}
    (hc : c ∈ Segments.polyline xs) :
    decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh) = true :=
  decide_eq_true (Tile.Construction.Chain.TemplateBoxes.polyline_inReg h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [hCells, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.startT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.startTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [aPCells, aPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.acontT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.acontTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [astopCells, Tile.Construction.Return.TemplateTurns.astopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.astopTurns, Segments.InReg])
      hc

theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [binCells, Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.binForkTurns,
      Segments.InReg]) hc

theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bPCells, bPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.bcontT_poly,
    Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.bcontTurns,
          Tile.Construction.Return.TemplateTurns.binForkTurns, Segments.InReg]) hc

theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bstopCells, Tile.Construction.Return.TemplateTurns.bstopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.bstopTurns, Segments.InReg])
      hc

theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12
    [Tile.Construction.Return.Generated.cprimeIn.cell] =
    true := by
  simp [boxB, Tile.Construction.Return.Generated.cprimeIn,
      Tile.Construction.Return.Generated.Entry.cell]

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

end Native

end

end Tile.Construction.Return.CdNativeJ



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

end Tile.Construction.Native.ZoneTable



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.ProbeTailInTailNative
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailInTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Intake.OutHeight
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OutHeight

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming opp)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_ InCube)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The reset tail has height at most `5` (`resetTail_cells`). -/
theorem resetTail_z_le (p : Parity) :
    (resetTail p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetTail_cells he
    exact decide_eq_true (by omega)

/-- The reset column has height at most `9` (`colT_cells`). -/
theorem resetColumn_z_le (p : Parity) (first : Bool) :
    (colT p first).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := colT_cells he
    exact decide_eq_true (by omega)

/-- The reset head has height at most `11` (`resetHead_cells`). -/
theorem resetHead_z_le (p : Parity) :
    (resetHead p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetHead_cells he
    exact decide_eq_true h

theorem resetColumns_z_le (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) : e.1.2.2 ≤ 11 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (resetColumn_z_le p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem reset_z_le (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) : e.1.2.2 ≤ 11 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumns_z_le p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

end Tile.Construction.Intake.OutHeight



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Progress.ReceiverIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ReceiverIdentity

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

/-- The HEAD site depends only on the receiver block and the side. -/
theorem headPosition_eq {c₁ c₂ : ReceiverContext code} (hr : c₁.receiver = c₂.receiver)
    (hs : c₁.side = c₂.side) : c₁.headPosition = c₂.headPosition := by
  unfold ReceiverContext.headPosition ReceiverContext.place
  rw [hr,hs]

end

end Tile.Construction.Progress.ReceiverIdentity



end

-- source: Tile.Construction.Progress.ContextUnique
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ContextUnique

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.ReceiverIdentity

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **Context identity in every actual history.** Receiver material of two contexts
with the same receiver block and side belongs to the same context: their HEADs sit at
one site (`headPosition_eq`), hence are one occurrence, whose registration is a single
source value. -/
theorem context_unique_any {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    {o₁ o₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code} {r₁ : ReceiverRole hcode hseed c₁}
    {r₂ : ReceiverRole hcode hseed c₂}
    (h₁ : (ancestry.registration o₁).source = .receiver c₁ r₁)
    (h₂ : (ancestry.registration o₂).source = .receiver c₂ r₂)
    (hr : c₁.receiver = c₂.receiver) (hs : c₁.side = c₂.side) : c₁ = c₂ := by
  obtain ⟨a,-,⟨col₁,idx₁,ha,-⟩,-,hpa,-⟩ := receiver_head_root ancestry h₁
  obtain ⟨b,-,⟨col₂,idx₂,hb,-⟩,-,hpb,-⟩ := receiver_head_root ancestry h₂
  have hab : a = b := occurrence_eq_of_position history
    (hpa.trans ((headPosition_eq hr hs).trans hpb.symm))
  subst hab
  rw [ha] at hb
  simp only [AuthSource.receiver.injEq] at hb
  exact hb.1

end

end Tile.Construction.Progress.ContextUnique



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) :=
  context_centre_at context

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem ownRetCd_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : OwnRetCd c s) : OwnClaim c s := by
  obtain ⟨r,hr,rfl⟩ := hP
  cases r with
  | claim => rfl
  | q6 => exact (hr.elim id id).elim
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem ownRetCd_edge (c : ReceiverContext code) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : OwnRetCd c t) : OwnClaim c t ∨ OwnRetCd c s := by
  obtain ⟨r,hr,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    cases edge with
    | claim i tip => exact Or.inl rfl
    | claimRet i first => exact Or.inr ⟨.claim,Or.inr trivial,rfl⟩
    | ret i j next => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | retCd i j last first => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | cd i j next => exact Or.inr ⟨.cd i,Or.inl trivial,rfl⟩
    | q6 => exact (hr.elim id id).elim
    | q6Column => exact (hr.elim id id).elim
    | q6Chain => exact (hr.elim id id).elim
    | chain => exact (hr.elim id id).elim
    | chainProbe => exact (hr.elim id id).elim
    | probe => exact (hr.elim id id).elim
    | probeReset => exact (hr.elim id id).elim
    | reset => exact (hr.elim id id).elim
    | resetProbe => exact (hr.elim id id).elim
    | probeApex => exact (hr.elim id id).elim
    | apex => exact (hr.elim id id).elim
  | outgoingReceiver before context column index =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    exact (hr.elim id id).elim
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

/-- RET/CD/claim material of a context has an actual claim of that same context. -/
theorem retCd_own_claim {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : IsRetCd r ∨ IsClaim r) :
    ∃ q : history.NonseedOccurrence, (ancestry.registration q).source = .receiver c .claim := by
  obtain ⟨q,-,hq⟩ := exists_ancestor (ownRetCd_init c) (ownRetCd_edge c) ancestry o ⟨r,hr,hreg⟩
  exact ⟨q,hq⟩

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj claim_at rotP_flat)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

/-- A RET site is the lane point of a native RET walk cell. -/
theorem ret_site (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ∃ en ∈ _, ((context.retMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨en, hen, rfl⟩

/-- A CD site is the lane point of a C′/D′ cell. -/
theorem cd_site (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ c ∈ Tile.Construction.Return.CdNativeJ.cellsK (Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
              (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
                (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  show ∃ c ∈ _, ((context.cdMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨c, hc, rfl⟩

/-- RET walk cells. -/
theorem ret_cell_mem {n : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
  rw [← walk_cells]
  exact List.mem_map_of_mem (List.mem_append_left _ hen)

/-- Claim and APEX tiles are lane points at `z = -14`, `x ≥ 32L-1`. -/
theorem apexClaim_far (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hr : (∃ i, r = .apex i) ∨ r = .claim) :
    ∃ q : Position 3, 32 * Lz code.tiles.length - 1 ≤ q 0 ∧ q 2 = -14 ∧
      r.move.1 = context.place q := by
  rcases hr with ⟨i, rfl⟩ | rfl
  · have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds i
    refine ⟨_, ?_, ?_, apex_lane context i⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl
  · refine ⟨_, ?_, ?_, claim_lane context⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Select.Clearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Clearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Seed.Interior

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- SELECT's local origin is lane point `(0,17,0)`. -/
theorem selectFrame_lane (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.place (Position.translate ![0,17,0] u) := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val)
      u =
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side u :=
    (Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie u).symm
  have heq : (context.selectFrame hcode hseed).place u =
      context.cdPlace hcode hseed u := by
    unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
      ReceiverContext.cdPlace
    simp only
    rw [hrot]
    unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
    simp only [Position.translate, add_zero, Tile.Construction.Return.RetNativeJ.rotP_add]
    abel
  rw [heq]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

end

end Tile.Construction.Select.Clearance



end

-- source: Tile.Construction.Intake.OwnIntakeCd
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeCd

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section CD

open Tile.Construction.Return.CdNativeJ

theorem head_facts : ∀ h ∈ headC,
    (h.1 = -3 ∧ -4 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ -2 ≤ h.2.2 ∧ h.2.2 ≤ 0 ∧ (h.2.2 = -2 → h.2.1 ≤ 0)) ∨
      (h.2.2 = 0 ∧ 3 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ (h.1 = -2 ∨ h.1 = -1)) := by decide

theorem per_facts : ∀ c ∈ perC, (c.2.1 = 3 ∨ c.2.1 = 4) ∧ -33 ≤ c.1 ∧ c.1 ≤ -1 ∧
    ((c.2.2 = -1 ∧ -32 ≤ c.1) ∨ c.2.2 = 0) := by decide

theorem tail_facts : ∀ c ∈ tailC, c.1 = -1 ∧ c.2.2 = 0 ∧ (c.2.1 = 1 ∨ c.2.1 = 2) := by decide

theorem cdLane_of (K : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (hc : c ∈ cellsK K) :
    CdLane K c.1 (17 + c.2.1) c.2.2 := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have hf := head_facts h hh
    obtain ⟨x, y, z⟩ := h
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    rcases hf with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_persC hc
    have hf := per_facts c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hj : (j : ℤ) ≤ K := by exact_mod_cast hj2
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨by omega, (j : ℤ), hj1', ?_⟩))⟩
    rcases h4 with ⟨h5, h6⟩ | h5
    · exact Or.inl ⟨h5, by omega⟩
    · exact Or.inr ⟨h5, by omega⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have hf := tail_facts t ht
    obtain ⟨x, y, z⟩ := t
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero, Nat.cast_zero, mul_zero] at hf ⊢
    obtain ⟨h1, h2, h3⟩ := hf
    have hK : (0 : ℤ) ≤ K := by positivity
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

end CD

section Chain

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.ScheduleIdx

theorem kindIdx_lt (k : CKind) : kindIdx k < 9 := by
  cases k <;> simp [kindIdx]

theorem chainTurns_corners (k : CKind) : chainTurns k = chainCorners (kindIdx k) := by
  cases k <;> rfl

/-- A template entry's cell lies on the polyline of its kind's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell {k : CKind} {e : Tile.Construction.Chain.Chain.Entry} (he : e ∈ chainTmpl k) :
    (e.1, e.2.1, e.2.2.1) ∈ Tile.Geometry.Segments.polyline (chainCorners (kindIdx k)) := by
  have h := List.mem_map_of_mem (f := Tile.Construction.Chain.Chain.Entry.cell) he
  rw [← chainTurns_corners, ← cellsK_poly]
  exact h

/-- A chain-schedule key is a column-shifted template cell of a route part. -/
theorem chain_entry (C M : ℕ) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    ∃ part ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
        (mtail C ++ (qtail 2 C ++ wtail C M)) : List (CKind × ℤ)),
      ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1) := by
  obtain ⟨part, hp, hpe⟩ := (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainRouteIdx
      _ e).mp he
  unfold chainPieceIdx at hpe
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpe
  refine ⟨part, hp, t, ht, ?_⟩
  simp [addKey, col, Entry.cell]

end Chain

section Sched

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

/-- A complete-chronology key is a CHAIN key or has `z ≤ -3` (PROBE rows `z ≤ -7`,
reset rows `z ≤ -3`). -/
theorem complete_cases (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) : e ∈ chainIdx C M ∨ e.1.2.2 ≤ -3 := by
  rcases (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_complete C M ds e).mp he with
      hChain | ⟨row, hrow, hProbe⟩ | ⟨row, hrow, hReset⟩
  · exact Or.inl hChain
  · have hb := probePassIdx_bound (rowParity row) (rowOffsetKey C M ds row)
      pInitial (probeWord (rowWord ds row)) e hProbe
    simp only [rowOffsetKey] at hb
    right; omega
  · simp only [Tile.Construction.Chain.ProbeTailScheduleEntryPieces.resetAbs, shiftEntries,
      List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := Tile.Construction.Intake.OutHeight.reset_z_le (rowParity row)
        (probeTail ds row).length u hu
    simp only [addKey, rowOffsetKey]
    right; omega

end Sched

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Roles

end

end Tile.Construction.Intake.OwnIntakeCd



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Select.OwnClearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.OwnClearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet Tile.Construction.Intake.OwnIntakeCd

open Tile.Construction.Select.Clearance

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The complete P5 chronology consists of CHAIN keys and negative-height cells. -/
theorem completeS_chain_or_low (n : Nat) {S : System 3 String} {s : Fin 4}
    {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    (∃ e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n),
      pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1) ∨ pl.position 2 ≤ -3 := by
  have hp := List.mem_map_of_mem (f := fun pl : S.Placement => pl.position) hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0,hpl0,hpos⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl0
  obtain ⟨e,he,hek⟩ := List.mem_map.mp hcell
  rw [hpos] at hek
  have hkey : pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [hek]
    funext i; fin_cases i <;> rfl
  rcases complete_cases _ _ _ e he with hc | hz
  · exact Or.inl ⟨e,hc,hkey⟩
  · right
    rw [hkey]
    exact hz

end

end Tile.Construction.Select.OwnClearance



end

-- source: Tile.Construction.Intake.DeliveryOwnReceiverApart
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryOwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Intake.OwnIntakeCd Tile.Construction.Select.Clearance Tile.Construction.Select.OwnClearance

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Templates

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt)

open Tile.Construction.Return.RetSep (G0 G1 G2)

/-- Every cell of a CHAIN template polyline (`Tile.Construction.Intake.OwnIntakeCd.chainCorners`) is
at row `≤ 25`. -/
theorem chain_turns_row : ∀ n < 9, ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners n),
    c.2.1 ≤ 25 := by
  decide +kernel

/-- Every CHAIN template cell is at template row `≤ 25`. -/
theorem chain_row_le (k : CKind) : ∀ t ∈ chainTmpl k, t.2.1 ≤ 25 :=
  fun _ ht => chain_turns_row (kindIdx k) (kindIdx_lt k) _ (tmpl_cell ht)

/-- Return polyline facts: height `≥ -1`, `x ∈ [-32,2]`, rows `2…25`; the low rows `≤ 7`
of `G0` are the tail columns `0,1` at height `≥ 0`; `G1`, `G2` start at row `8`. -/
theorem g0_facts : ∀ a ∈ G0, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 1 ∧ 2 ≤ a.2.1 ∧ a.2.1 ≤
    25 ∧
    (a.2.1 ≤ 7 → (a.1 = 0 ∨ a.1 = 1) ∧ 0 ≤ a.2.2) := by decide

theorem g1_facts : ∀ a ∈ G1, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤
    25 := by
  decide

theorem g2_facts : ∀ a ∈ G2, -1 ≤ a.2.2 ∧ a.2.2 ≤ 11 ∧ -32 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤
    25 := by
  decide

/-- The same contacts on the template polylines
(`Tile.Construction.Intake.OwnIntakeCd.chainCorners`), with the kind given by its number
(`Tile.Construction.Intake.OwnIntakeCd.kindIdx`: `M` is `2`, `HE` is `3`). -/
theorem contactN0 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G0,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN0 n (t.1 - a.1 + 1) = true := by
  decide +kernel

theorem contactN1 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G1,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN1 n (t.1 - a.1 + 1) = true := by
  decide +kernel

theorem contactN2 : ∀ n < 9, ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners n), ∀ a ∈ G2,
    t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
      okN2 n (t.1 - a.1 + 1) = true := by
  decide +kernel

theorem ok0_eq (k : CKind) (d : ℤ) : ok0 k d = okN0 (kindIdx k) d := by
  cases k <;> simp [ok0, okN0, kindIdx]

theorem ok1_eq (k : CKind) (d : ℤ) : ok1 k d = okN1 (kindIdx k) d := by
  cases k <;> simp [ok1, okN1, kindIdx]

theorem ok2_eq (k : CKind) (d : ℤ) : ok2 k d = okN2 (kindIdx k) d := by simp only [ok2, okN2]

/-- A contact check on the template polyline gives the check on the template entries
(`Tile.Construction.Intake.OwnIntakeCd.tmpl_cell`). -/
theorem contactB_of_N (k : CKind) (G : List Pt) (ok : CKind → ℤ → Bool) (okN : ℕ → ℤ → Bool)
    (hok : ∀ d, ok k d = okN (kindIdx k) d)
    (h : ∀ t ∈ Tile.Geometry.Segments.polyline (chainCorners (kindIdx k)), ∀ a ∈ G,
      t.2.1 = a.2.1 + 17 → t.2.2 = a.2.2 → (t.1 - a.1 + 1) % 32 = 0 →
        okN (kindIdx k) (t.1 - a.1 + 1) = true) :
    ContactB k G ok = true := by
  simp only [ContactB, List.all_eq_true, decide_eq_true_eq]
  intro t ht a ha h1 h2 h3
  rw [hok]
  exact h _ (tmpl_cell ht) a ha h1 h2 h3

theorem contact0 (k : CKind) : ContactB k G0 ok0 = true :=
  contactB_of_N k G0 ok0 okN0 (ok0_eq k) (contactN0 (kindIdx k) (kindIdx_lt k))

theorem contact1 (k : CKind) : ContactB k G1 ok1 = true :=
  contactB_of_N k G1 ok1 okN1 (ok1_eq k) (contactN1 (kindIdx k) (kindIdx_lt k))

theorem contact2 (k : CKind) : ContactB k G2 ok2 = true :=
  contactB_of_N k G2 ok2 okN2 (ok2_eq k) (contactN2 (kindIdx k) (kindIdx_lt k))

end Templates

section Q6

/-- High Q6SER cells: from row `19` at height `≥ -1` the column offset is in `[-1,30]`;
from row `25` the height is `≤ -2` (the source station cells,
`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`). -/
theorem q6_high {g : ℕ} (hg : g < 7) {u : Position 3}
    (hu : u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g) :
    (19 ≤ u 1 → -1 ≤ u 2 → -1 ≤ u 0 ∧ u 0 ≤ 30) ∧ (25 ≤ u 1 → u 2 ≤ -2) ∧ u 1 ≤ 25 := by
  obtain ⟨-, -, h25, hhigh, hrow, -, -⟩ := Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg
      hu
  exact ⟨hhigh, hrow, h25⟩

end Q6

section Parts

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

theorem mtail_le : ∀ (i : ℕ) (part : CKind × ℤ), part ∈ mtail i →
    (part.1 = .M → part.2 ≤ i) ∧ (part.1 = .HE → part.2 = 1)
  | 0, part, h => by
    simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | i + 1, part, h => by
    simp only [mtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mtail_le i part h
      exact ⟨fun hk => by have := h1 hk; push_cast; omega, h2⟩

theorem qtail_kind : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ qtail c k →
    part.1 = .Q ∨ part.1 = .TC
  | 0, c, part, h => by
    simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | k + 1, c, part, h => by
    simp only [qtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact qtail_kind k (c + 1) part h

theorem wtail_kind : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ wtail c k →
    part.1 = .W ∨ part.1 = .HS
  | 0, c, part, h => by
    simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  | k + 1, c, part, h => by
    simp only [wtail, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact wtail_kind k (c - 1) part h

/-- `M` columns are at most `C`, and `HE` sits at column `1`. -/
theorem parts_M_HE (C M : ℕ) (part : CKind × ℤ)
    (h : part ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)) : List (CKind × ℤ))) :
    (part.1 = .M → part.2 ≤ C) ∧ (part.1 = .HE → part.2 = 1) := by
  simp only [List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | h | h | h
  · simp
  · simp
  · exact mtail_le C part h
  · rcases qtail_kind C 2 part h with hk | hk <;> rw [hk] <;> simp
  · rcases wtail_kind M C part h with hk | hk <;> rw [hk] <;> simp

end Parts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

theorem chainKey_lane (n : ℕ) (e : Tile.Construction.Probe.ScheduleIdx.IdxEntry)
    (he : e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    RoleLane n (Tile.Construction.Intake.LaneExtra.keyPos e.1) := by
  obtain ⟨part, hp, t, ht, hpt⟩ := chain_entry _ _ e he
  left
  refine ⟨part, hp, t, ht, ?_, ?_, ?_⟩ <;>
    simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
        Tile.Construction.Intake.LaneExtra.keyPos_1, Tile.Construction.Intake.LaneExtra.keyPos_2,
        hpt]

theorem completeS_roleLane (n : ℕ) {S : System 3 String} {s : Fin 4} {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    RoleLane n pl.position := by
  rcases completeS_chain_or_low n hmem with ⟨e, he, hpos⟩ | hz
  · rw [hpos]; exact chainKey_lane n e he
  · exact Or.inr (Or.inl (by omega))

/-- **Every own receiver role is a lane point of `RoleLane` shape.** -/
theorem role_lane (context : ReceiverContext code) (r : ReceiverRole hcode hseed context) :
    ∃ q : Position 3, r.move.1 = context.place q ∧ RoleLane code.tiles.length q := by
  cases r with
  | q6 column index =>
    show ∃ q, ((context.q6Moves column).get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.q6Moves at hm
    dsimp only at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, hu⟩ := q6_piece_geom context.original.bits context.word_eq
      context.fields.fields_length column.val column.isLt hmv
    obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
    have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length + 2 := by
      rw [context.word_eq, ← receiverC_eq]
      exact context.fields.full_length
    have hcol : column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
      have := column.isLt; omega
    refine ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨g, hg, mv.1, hu, column.val, hcol, ?_, c1, c2⟩))⟩
    rw [c0]
  | chain index =>
    show ∃ q, (context.chainMoves.get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.chainMoves at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
    have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
        (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
          Prod.fst := List.mem_map_of_mem hmv
    rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
    obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
    obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
    have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
      rw [← hk, ← heq]
      funext i
      fin_cases i <;> rfl
    refine ⟨_, rfl, ?_⟩
    rw [hpt]
    exact chainKey_lane _ e he
  | probe row index =>
    show ∃ q, ((context.probeMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.probeMoves hcode hseed row) index
    unfold ReceiverContext.probeMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.probeMoves
    rw [← hpos]
    have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
      have h := row.isLt
      simp only [ReceiverContext.height,receiverHeight_eq] at h
      rw [context.probe_eq,receiverProbe_eq,Tile.Construction.Intake.TailRuns.val_seedProbe]
      exact h
    have hmem := probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
    rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
      show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
          context.probe_eq,
      receiverProbe_eq] at hmem
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | reset row index =>
    show ∃ q, ((context.resetMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.resetMoves hcode hseed row) index
    unfold ReceiverContext.resetMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.resetMoves
    rw [← hpos]
    have hrow := row.isLt
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq,context.probe_eq,
      receiverProbe_eq] at hpl
    simp only [ReceiverContext.height,receiverHeight_eq] at hrow
    rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
    have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | apex index =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context (.apex index) (Or.inl ⟨index, rfl⟩)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | claim =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context .claim (Or.inr rfl)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | ret index =>
    obtain ⟨en, hen, he⟩ := ret_site context index
    refine ⟨_, he, Or.inr (Or.inl ?_)⟩
    have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds (ret_cell_mem hen)
    simp only [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos,
      Tile.Construction.Return.Generated.cellPos_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  | cd index =>
    obtain ⟨c, hc, he⟩ := cd_site context index
    refine ⟨_, he, Or.inr (Or.inr (Or.inr ?_))⟩
    have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
            Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
      exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
          code.tiles.length)
    have hcd := cdLane_of _ c hc
    obtain ⟨cx, cy, cz⟩ := c
    simp only [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have e0 : 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length) +
        (-32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ)
          + cx) = cx := by omega
    simp only at hcd
    convert hcd using 1 <;> omega

end Roles

/-- A trunk lane point is no own receiver role. -/
theorem trunk_not_role (n : ℕ) {q : Position 3} (ht : TrunkLane n q) : ¬RoleLane n q := by
  obtain ⟨h1, -, h2, -⟩ := ht
  rintro (⟨part, -, t, ht, -, hy, -⟩ | hz | ⟨g, hg, u, hu, j, -, -, hy, -⟩ | hcd)
  · have := chain_row_le part.1 t ht; omega
  · omega
  · have := (q6_high hg hu).2.2; omega
  · obtain ⟨-, hY, -⟩ := hcd; omega

section Cells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh routeM routeM_eq routeM_fst)

open Tile.Construction.Return.RetSep (G0 G1 G2 cell_cases)

/-- Return and handoff cells: height `-1…11`, `x ∈ [-33, 32(m+1)]`, rows `2…25`; the rows
`≤ 7` are the two tail columns `32(m+1)-1`, `32(m+1)` at height `≥ 0`. -/
theorem cell_facts (m : ℕ) (cl : Pt) (h : cl ∈ cellsM m ++ [headCell m]) :
    -1 ≤ cl.2.2 ∧ cl.2.2 ≤ 11 ∧ -33 ≤ cl.1 ∧ cl.1 ≤ 32 * ((m : ℤ) + 1) ∧
      2 ≤ cl.2.1 ∧ cl.2.1 ≤ 25 ∧
      (cl.2.1 ≤ 7 → (cl.1 = 32 * ((m : ℤ) + 1) - 1 ∨ cl.1 = 32 * ((m : ℤ) + 1)) ∧
        0 ≤ cl.2.2) := by
  rcases cell_cases m cl h with ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1, hlow⟩ := g0_facts a ha
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 hlow ⊢
    push_cast
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => ?_⟩
    obtain ⟨hx, hz⟩ := hlow (by omega)
    exact ⟨by omega, by omega⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1⟩ := g1_facts a ha
    have hk : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => by omega⟩
  · obtain ⟨z0, z1, x0, x1, y0, y1⟩ := g2_facts a ha
    obtain ⟨ax, ay, az⟩ := a
    simp only [sh, Prod.mk_add_mk] at z0 z1 x0 x1 y0 y1 ⊢
    push_cast
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hy => by omega⟩

variable {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool} {start : ℕ}

/-- Every keyed-return move is a return cell. -/
theorem return_cell (exit : CbpExit word side odd start) {C : ℕ} (hlen : word.bits.length = C + 2)
    {mv : StringMove} (hmv : mv ∈ exit.returnMoves) :
    ∃ cl ∈ cellsM (C + 1) ++ [headCell (C + 1)], mv.1 = P cl := by
  unfold CbpExit.returnMoves at hmv
  obtain ⟨mv0, hmv0, rfl⟩ := List.mem_map.mp hmv
  have hroute : mv0.1 ∈ (routeM (word.bits.length - 1)).map Prod.fst := by
    rw [routeM_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hmv0)
  rw [routeM_fst] at hroute
  obtain ⟨cl, hcl, hpc⟩ := List.mem_map.mp hroute
  have hm : word.bits.length - 1 = C + 1 := by omega
  rw [hm] at hcl
  exact ⟨cl, List.mem_append_left _ hcl, hpc.symm⟩

/-- The extra is the handoff head cell. -/
theorem extra_cell (exit : CbpExit word side odd start) {C : ℕ} (hlen : word.bits.length = C + 2)
    {mv : StringMove} (hmv : mv ∈ exit.extraMoves) :
    ∃ cl ∈ cellsM (C + 1) ++ [headCell (C + 1)], mv.1 = P cl := by
  unfold CbpExit.extraMoves at hmv
  rw [List.mem_singleton] at hmv
  subst hmv
  refine ⟨headCell (C + 1), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  have hcol : exit.column.val = C + 1 := by have := exit.final; omega
  show Position.translate _ _ = _
  rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt, hcol]
  funext i
  fin_cases i <;>
    simp [headCell, sh, P, Tile.Checker.TreeStock.pos, Position.translate_apply] <;> ring

end Cells

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Dispatch.Cube

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (c : ReceiverContext code)
  (hf : root.frame = c.selectFrame hcode hseed)

include h hf

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

end Trunk

section SelectCells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh)

open Tile.Construction.Return.RetSep (G0 G1 G2 cell_cases)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

theorem mod_zero (a b : ℤ) (h : a = 32 * b) : a % 32 = 0 := by
  rw [h]; simp

/-- **A SELECT extra/return cell is no own receiver role** (M3 §7.5 items 2–4). -/
theorem selCell_not_role (n : ℕ) (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C n + 1) ++
        [headCell (Tile.Construction.Model.PayloadScale.r5C n + 1)]) :
    ¬RoleLane n ![cl.1, 17 + cl.2.1, cl.2.2] := by
  obtain ⟨z0, z1, x0, x1, y0, y1, hlow⟩ := cell_facts _ cl hcl
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  rintro (⟨part, hpart, t, ht, hx, hy, hz⟩ | hz | ⟨g, hg, u, hu, j, hj, hx, hy, hz⟩ | hcd)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx hy hz
    obtain ⟨hMc, hHE⟩ := parts_M_HE _ _ part hpart
    rcases cell_cases _ cl hcl with ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact0 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      push_cast at hx
      have hc' := hc (by omega) hz.symm
        (mod_zero _ ((Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 1 + 1 - part.2)
            (by linarith))
      simp only [ok0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
      rcases hc' with ⟨hk, hd⟩ | ⟨hk, hd⟩
      · have := hMc hk; omega
      · have := hHE hk; omega
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact1 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      have hc' := hc (by omega) hz.symm (mod_zero _ ((k : ℤ) - part.2) (by linarith))
      simp only [ok1, Bool.and_eq_true, decide_eq_true_eq] at hc'
      obtain ⟨hk, hd⟩ := hc'
      have := hHE hk; omega
    · have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp (contact2 part.1) t ht) a ha)
      simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hx hy hz
      have hc' := hc (by omega) hz.symm (mod_zero _ (-part.2) (by push_cast at hx; linarith))
      simp [ok2] at hc'
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx hy hz
    obtain ⟨hhigh, hrow25, hrow⟩ := q6_high hg hu
    have hj' : (j : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C n + 1 := by
      have : j ≤ Tile.Construction.Model.PayloadScale.r5C n + 1 := by omega
      exact_mod_cast this
    by_cases h8 : cl.2.1 ≤ 7
    · obtain ⟨hxl, -⟩ := hlow h8
      obtain ⟨-, hu0⟩ := hhigh (by omega) (by omega)
      push_cast at hxl
      omega
    · have := hrow25 (by omega)
      omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hcd
    obtain ⟨hY1, hY2, -, -, hX, -⟩ := hcd
    have hK : ((Tile.Construction.Model.PayloadScale.r5C n -
        Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) ≤
        Tile.Construction.Model.PayloadScale.r5C n := by
      exact_mod_cast Nat.sub_le _ _
    obtain ⟨hxl, -⟩ := hlow (by omega)
    push_cast at hxl
    omega

/-- The lane point of a SELECT-frame cell. -/
theorem selectFrame_cell (context : ReceiverContext code) (cl : Pt) :
    (context.selectFrame hcode hseed).place (P cl) = context.place
        ![cl.1, 17 + cl.2.1, cl.2.2] := by
  rw [selectFrame_lane]
  congr 1
  funext i
  fin_cases i <;> simp [P, Position.translate_apply] <;> ring

end SelectCells

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- A raw station move of a role's word is the position of a native station role with the same
word, side, parity and frame. -/
theorem station_role (role : SelectStationRole) (col : Fin role.word.bits.length)
    (trace : SelectColumn role.side role.odd role.word.bits col) {mv : StringMove}
    (hmv : mv ∈ stationRaw role.side role.odd role.word.bits.length col.val trace.row) :
    ∃ role' : SelectStationRole, role'.word = role.word ∧ role'.side = role.side ∧
      role'.odd = role.odd ∧ role'.frame = role.frame ∧ role.frame.place mv.1 = role'.position := by
  unfold stationRaw at hmv
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hslot
  refine ⟨⟨role.word, role.side, role.odd, col, trace, ⟨i, hi⟩, role.frame, role.frame_eq⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  unfold SelectStationRole.position SelectStationRole.localPosition SelectStationRole.station
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
  simp only [hget]

theorem scriptRole_of {c : ReceiverContext code} {role role' : SelectStationRole}
    (hr : ScriptRole hcode hseed c role) (hw : role'.word = role.word) (hs : role'.side = role.side)
    (ho : role'.odd = role.odd) (hf : role'.frame = role.frame) : ScriptRole hcode hseed c role' :=
  ⟨hw.trans hr.1, hs.trans hr.2.1, ho.trans hr.2.2.1, hf.trans hr.2.2.2⟩

/-- Every SELECT continuation move is a native station or a lane return cell. -/
theorem selectContinuation_cases (sel : Tile.Construction.Intake.SourceSelection.SourceSelection
    cert x u)
    (c : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ selectContinuation sel) :
    (∃ role' : SelectStationRole, ScriptRole hcode hseed c role' ∧ m.1 = role'.position) ∨
      ∃ cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
          [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)],
        m.1 = c.place ![cl.1, 17 + cl.2.1, cl.2.2] := by
  have hlen : sel.role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [hr.1]; exact Tile.Construction.Select.Cube.selectWord_length c
  unfold selectContinuation at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · unfold takeRest placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        obtain ⟨role', hw, hs, ho, hf, he⟩ := station_role sel.role sel.role.column sel.role.trace
          (List.mem_of_mem_drop hmv)
        exact Or.inl ⟨role', scriptRole_of hr hw hs ho hf, he⟩
      · unfold laterStations at hm
        obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        unfold placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        obtain ⟨role', hw, hs, ho, hf, he⟩ := station_role sel.role col
          (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt) hmv
        exact Or.inl ⟨role', scriptRole_of hr hw hs ho hf, he⟩
    · unfold placed at hm
      obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨cl, hcl, he⟩ := extra_cell sel.exit hlen hmv
      refine Or.inr ⟨cl, hcl, ?_⟩
      show sel.role.frame.place mv.1 = _
      rw [he, hr.2.2.2, selectFrame_cell]
  · unfold placed at hm
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨cl, hcl, he⟩ := return_cell sel.exit hlen hmv
    refine Or.inr ⟨cl, hcl, ?_⟩
    show sel.role.frame.place mv.1 = _
    rw [he, hr.2.2.2, selectFrame_cell]

/-- **The delivery prefix before the arm misses every own receiver role.** -/
theorem delivery_ne_own (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (c : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    (r : ReceiverRole hcode hseed c) : ∀ m ∈ delivery sel bay, m.1 ≠ r.move.1 := by
  intro m hm
  obtain ⟨q', hq', hrl⟩ := role_lane c r
  rw [hq']
  rcases List.mem_append.mp hm with hm | hm
  · rcases selectContinuation_cases sel c hr hm with ⟨role', hr', he⟩ | ⟨cl, hcl, he⟩
    · rw [he, ← hq']; exact station_ne_receiver c role' hr' r
    · rw [he]
      intro heq
      rw [← place_inj c heq] at hrl
      exact selCell_not_role _ cl hcl hrl
  · obtain ⟨q, hq, he⟩ := trunk_lane sel.anchored bay c (sel.root_frame.trans hr.2.2.2) m hm
    rw [he]
    intro heq
    rw [place_inj c heq] at hq
    exact trunk_not_role _ hq hrl

end Select

end

end Tile.Construction.Intake.DeliveryOwnReceiverApart



end

-- source: Tile.Construction.Intake.OwnReceiverPreApart
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnReceiverPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Progress.CaseClaimNoEntry (IsRetCd retCd_own_claim)

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **AMB-O, receiver sources.** No old occurrence registered as a receiver role of the source
block sits on a site of the delivery prefix `pre sel bay fork`. -/
theorem receiver_pre_apart_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c),
      (cert.ancestry.registration o).source = .receiver c r →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      (cert.history.placement o).position = a.1 → False := by
  intro a ha o c r hreg hown hpos
  rw [hreg] at hown
  change c.receiver = sel.root.word.sender at hown
  have n := (cert.ancestry.registration o).node_eq
  rw [hreg] at n
  have hp : a.1 = r.move.1 := by
    have h1 := congrArg Prod.fst n
    simp only [AuthSource.move] at h1
    rw [h1, hpos]
  obtain ⟨src, c0, idx, -, hcd, hw, hs, ho, hf⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice
      sel.take_reg
  have hsr : ScriptRole hcode hseed c0 sel.role := ⟨hw, hs, ho, hf⟩
  have h0 : c0.receiver = sel.root.word.sender := by
    rw [sel.root_sender, ← sel.receiver_eq]
    have h1 : sel.role.word.sender = c0.receiver :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender hw
    have h2 : sel.role.word.sender = sel.context.receiver :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.sender sel.word_eq
    exact h1.symm.trans h2
  obtain ⟨q0, -, hq0⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry src c0 (.cd idx) hcd
        trivial
  have hrec : c.receiver = c0.receiver := hown.trans h0.symm
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · by_cases hside : c.side = c0.side
    · have hc := Tile.Construction.Progress.ContextUnique.context_unique_any cert.ancestry hreg hq0
        hrec hside
      subst hc
      exact Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_own sel bay c hsr r a hd
          hp
    · by_cases hrc : IsRetCd r ∨ IsClaim r
      · obtain ⟨q, hq⟩ := retCd_own_claim cert.ancestry hreg hrc
        exact hside (congrArg ReceiverContext.side
          (Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any cert.ancestry
              hq hq0 hrec))
      · have hi : IsIntake r := by
          cases r <;> simp_all [IsRetCd, IsIntake, IsClaim]
        have hnc : ¬IsClaim r := fun h => hrc (Or.inr h)
        exact Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_losing sel bay c0 c hsr
            r hrec hside hi
          hnc a hd hp
  · exact Tile.Construction.Arm.OwnReceiverApart.arm_ne_role sel.anchored sel.canonical bay fork c
      hown r a
      harm hp

end Tile.Construction.Intake.OwnReceiverPreApart



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.OwnReceiverPreApart in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Progress.CaseEntry in
open Tile.Construction.Progress.CaseHeadNoClaim in
open Tile.Construction.Progress.CaseClaimNoEntry (IsRetCd) in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef),
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c),
      (cert.ancestry.registration o).source = .receiver c r →
      (cert.ancestry.registration o).source.owner = sel.root.word.sender →
      (cert.history.placement o).position = a.1 → False :=
  @Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart_proof
end
