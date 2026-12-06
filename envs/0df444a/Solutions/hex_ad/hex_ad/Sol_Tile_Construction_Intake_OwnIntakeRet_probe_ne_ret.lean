-- Prove2me | solution 1 for Tile.Construction.Intake.OwnIntakeRet.probe_ne_ret
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:09:40.101804+00:00
-- url     : https://prove2.me/submissions/417ca931-ee43-4860-8a2b-09f0017d9662

import Definitions.hex_1d.hex_e6.Def_Tile_Construction_Intake_ProbeTailRetSeparation
import Definitions.hex_28.hex_b7.Def_Tile_Construction_Probe_RowHistorySeparation
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_32.hex_6f.Def_Tile_Construction_Prefix_ReaderRetMiss
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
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
import Init.Data.Bool
import Init.Data.List.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Batteries.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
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
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Directed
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
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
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
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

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

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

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

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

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

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells

theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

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

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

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

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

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

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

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

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

theorem mem_cells_map {L : List Entry} {e : Entry} (he : e ∈ L) : e.cell ∈ L.map Entry.cell :=
  List.mem_map.mpr ⟨e, he, rfl⟩

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- Every placement of the column pass is a column entry at its column. -/
theorem col_placement (S : System 3 Label) (p : Parity) (n : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    ∃ k : ℕ, ∃ e, ((k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) ∧
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((resetDriver p n).mem_passSchedule S true _ pl).mp hpl
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq0
  refine ⟨t.2.2.length, e, ?_, ?_⟩
  · have he' : e ∈ colT p t.1 := he
    rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at he'; exact Or.inl ⟨h2, he'⟩
    · rw [h1] at he'; exact Or.inr ⟨h2, he'⟩
  · exact station_pos p n _ _

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

theorem head_placement (S : System 3 Label) (p : Parity) (n : ℕ) (pl : S.Placement)
    (hpl : pl ∈ (headMoves p n).map (Move.toPlacement S)) :
    ∃ e ∈ resetHead p, pl.position = cp (-(n : ℤ)) (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, rfl⟩

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.GuideProducer (guideCell pgeoOf_lt)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox)

open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)

open Tile.Construction.Probe.ResetBoxes

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

theorem posCell_probePosition (r : Cell) : posCell (probePosition r) = r := by
  rcases r with ⟨x, y, z⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a PROBE6 row is a cell of one of the eight geometries
at the column `-j` of its station `j < length`. -/
theorem probe_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ j : ℕ, j < w.length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g, pl.position = cp (-(j : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t.2.2.length, (probeDriver p).stations_length_lt _ _ t ht,
    ⟨pgeoOf p t.1 t.2.1, pgeoOf_lt p t.1 t.2.1⟩, posCell q.1, ?_, ?_⟩
  · have hlen := plen_ok p t.1 t.2.1
    have hgeom : (localMoves p t.1 t.2.1).map Prod.fst = pgeom (pgeoOf p t.1 t.2.1) := by
      rw [localMoves_fst]
      unfold ptemplate
      rw [List.map_fst_zip (le_of_eq hlen)]
    have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

end Tile.Construction.Probe.RowReset



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Probe.LedgerChainSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Every chain cell is below the next probe generation: each template lies in its corner box
(`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top is at height at most 25. -/
theorem chain_y_checked (k : CKind) :
    (cellsK k).all (fun c => decide (c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true]
  intro c hc
  unfold cellsK at hc
  obtain ⟨e, he, hce⟩ := List.mem_map.mp hc
  subst hce
  have hb := (Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he).2.2.2.1
  have htop : (Tile.Construction.Chain.TemplateBoxes.chainHi k).2.1 ≤ 25 := by
    cases k <;> simp [Tile.Construction.Chain.TemplateBoxes.chainHi]
  exact decide_eq_true (le_trans hb htop)

end Tile.Construction.Probe.LedgerChainSeparation



end

-- source: Tile.Construction.Probe.RowHistorySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowHistorySeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Probe

open Tile.Construction.Probe.Reset Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport Tile.Construction.Probe.RowReset

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- An absolute probe placement is one of eight geometry classes at a
station column between the first station and the final station. -/
theorem probe_schedule_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      pl.position = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨j, hj, g, c, hc, heq⟩ :=
    probe_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨j, by simpa only [List.length_cons, Nat.lt_succ_iff] using hj, g, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- Every reset placement belongs to one of its four write classes, with
the column restrictions derived from `resetSchedule`, not assumed. -/
theorem reset_schedule_cell (S : System 3 Label) (p : Parity) (r : ℕ)
    (pl : S.Placement) (hpl : pl ∈ resetSchedule S p r) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ pl.position = cp a c := by
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
      exact ⟨0, 0, Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hpl
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        subst j
        simp [resetColumn]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        norm_num [resetColumn] <;> omega
  · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hpl
    exact ⟨3, -(r : ℤ), Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩

end Tile.Construction.Probe.RowHistorySeparation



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

-- source: Tile.Construction.Prefix.ReaderRetMiss
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetMiss

open Tile.ATAM Tile.Geometry

open Tile.Construction.Return.Generated Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderChainMaterial (qSchedule qgCells)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Prefix.Q6serGen (qgeoOf)

/-- Every cell of the rule-built RET templates (corner polylines) has height at least `-4`. -/
theorem ret_rule_y_low :
    (hCellsR ++ aPCellsR ++ astopCellsR ++ binCellsR ++ bPCellsR).all
      (fun c => decide (-4 ≤ c.2.1)) = true := by
  decide +kernel

/-- Every RET template cell has height at least `-4`: the templates are the rule-built
corner polylines (`Tile.Construction.Return.WinnerReturnForced.hCells_eq` …). -/
theorem ret_y_low :
    (hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells).all
      (fun c => decide (-4 ≤ c.2.1)) = true := by
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq]
  exact ret_rule_y_low

/-- A RET cell is high (its template sits at an anchor of height `17 k`,
`k ≥ 1`) or a low cell. -/
theorem ret_high_or_low {n m : ℕ} (hm : 1 ≤ m) {c : Cell}
    (h : c ∈ cellsWA n m ++ cellsWB m) : 13 ≤ c.2.1 ∨ c ∈ lowCells := by
  have hb := band_all ret_y_low
  have hy : ∀ x ∈ hCells ++ aPCells ++ astopCells ++ binCells ++ bPCells, -4 ≤ x.2.1 := hb
  rcases List.mem_append.mp h with h | h
  · left
    rcases mem_cellsWA h with ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩ | ⟨a, -, x, hx, rfl⟩
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
    · have := hy x (by simp [hx])
      simp only [addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · left
      have := hy x (by simp [hx])
      simp only [addCell, bAnchor]
      omega
    · by_cases ha0 : a = 0
      · subst ha0
        right
        have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
        rw [hx']
        simp [lowCells, hx]
      · left
        have := hy x (by simp [hx])
        simp only [addCell, bAnchor]
        omega
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp [lowCells, hx]
    · subst ha
      right
      have hx' : addCell (bAnchor 0) x = x := by simp [addCell, bAnchor]
      rw [hx']
      simp only [List.mem_singleton] at hx
      subst hx
      simp [lowCells]

end Tile.Construction.Prefix.ReaderRetMiss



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

theorem seedProbe_coupling (n : ℕ) :
    (probeWord (rowWord (seedProbe n) 0)).length = r5M n + 2 := by
  simp only [Tile.Construction.Probe.Word.probeRow_length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe,
    Tile.Construction.Model.Params.paddedBitsLE_length, Tile.Construction.Model.PayloadScale.r5M]
  omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



end

-- source: Tile.Construction.Native.ApexGeometryReduction
section

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



end

-- source: Tile.Construction.Intake.ProbeTailApexWriteSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailApexWriteSeparation

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowReset (pgCells)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowHistorySeparation (resetColumn)

/-- The actual row coordinates at every generation on the existing coupled
word domain. No bound on the number of columns or target size is used. -/
theorem row_coords (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (a : ℤ) (c : Cell) :
    (Position.translate (rowOffset C M ds i) (cp a c)) 0 =
        32 * ((C : ℤ) + 1) + 32 * a + c.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 1 =
        17 * ((i : ℤ) + 1) + c.2.1 ∧
      (Position.translate (rowOffset C M ds i) (cp a c)) 2 = -14 + c.2.2 := by
  rw [rowOffset_of_coupling C M ds hlen i]
  simp [Position.translate_apply, cp, cellPos, addCell, col, pos, add_assoc]

/-- Reuse the existing actual-chain geometry certificate. -/
theorem chain_y (S : System 3 Label) (C M : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (walkMoves C M).map (Move.toPlacement S)) :
    pl.position 1 ≤ 25 := by
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl
  have hm : mv.1 ∈ (walkMoves C M).map Prod.fst := List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨part, _, hp⟩ := mem_route hm
  rw [pm_fst] at hp
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hp
  have hb := List.all_eq_true.mp (Tile.Construction.Probe.LedgerChainSeparation.chain_y_checked
      part.1) c hc
  simp only [decide_eq_true_eq] at hb
  change mv.1 1 ≤ 25
  rw [← he]
  simpa only [cp, cellPos_one, addCell, col, zero_add] using hb

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

end Tile.Construction.Intake.ProbeTailApexWriteSeparation



end

-- source: Tile.Construction.Intake.ProbeTailRetSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailRetSeparation

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain hiding addCell cellPos cellPos_zero cellPos_one cellPos_two

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowReset (pgCells)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowHistorySeparation (resetColumn)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem ret_classify {n m : ℕ} {c : RC}
    (hc : c ∈ cellsWA n m ++ cellsWB m) :
    ∃ k : Fin 7, ∃ a : ℤ, ∃ r ∈ retClass k,
      c = addCell (retAnchor m k a) r ∧ retRange n m k a := by
  rcases List.mem_append.mp hc with hA | hB
  · rcases mem_cellsWA hA with
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩
    · exact ⟨0, a, r, hr, he, ha⟩
    · exact ⟨1, a, r, hr, he, ha⟩
    · exact ⟨2, a, r, hr, he, ha⟩
  · rcases mem_cellsWB hB with
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩ |
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩
    · exact ⟨3, a, r, hr, he, ha⟩
    · exact ⟨4, a, r, hr, he, ha⟩
    · exact ⟨5, a, r, hr, he, ha⟩
    · exact ⟨6, a, r, hr, he, ha⟩

theorem retClass_eq : ∀ k : Fin 7, retClass k = retClassR k
  | ⟨0, _⟩ => hCells_eq
  | ⟨1, _⟩ => aPCells_eq
  | ⟨2, _⟩ => astopCells_eq
  | ⟨3, _⟩ => binCells_eq
  | ⟨4, _⟩ => bPCells_eq
  | ⟨5, _⟩ => bstopCells_eq
  | ⟨6, _⟩ => congrArg (fun c => [c]) cprimeIn_cellR
  | ⟨_ + 7, h⟩ => absurd h (by omega)

/-- No cell of a station geometry, read from its source waypoints, meets a RET class in a
PROBE/RET contact. -/
theorem probe_ret_rule : ∀ (p b w : Bool) (k : Fin 7),
    ((probeSegments p b w).flatMap fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1
        ab.2).all
      (fun u => (retClassR k).all (fun r => !decide (ProbeBad k u r))) = true := by
  decide +kernel

theorem probe_ret_checked (g : Fin 8) (k : Fin 7) :
    (pgCells g).all (fun u =>
      (retClass k).all (fun r => !decide (ProbeBad k u r))) = true := by
  rw [retClass_eq]
  refine List.all_eq_true.mpr fun u hu => ?_
  rw [pgCells] at hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  rw [Tile.Construction.Probe.RowReset.posCell_probePosition]
  exact List.all_eq_true.mp (probe_ret_rule p b w k) v hv

theorem resetClassCells_eq (p : Parity) :
    ∀ g : ℕ, g < 4 → resetClassCells p g = resetCellsR g
  | 0, _ => by
    change (resetTail p).map Tile.Construction.Prefix.Q6serGen.resetEntryPt = resetCellsR 0
    simp only [Tile.Construction.Prefix.Q6serGen.resetTail_points, resetCellsR]
  | 1, _ => by
    change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map
        Tile.Construction.Prefix.Q6serGen.resetEntryPt =
      resetCellsR 1
    simp only [List.map_append, Tile.Construction.Prefix.Q6serGen.resetLowerFirst_points,
        Tile.Construction.Prefix.Q6serGen.resetWest_points,
      Tile.Construction.Prefix.Q6serGen.resetMfork_points, resetCellsR]
  | 2, _ => by
    change (resetLowerMid p ++ resetWest p ++ resetMfork p).map
        Tile.Construction.Prefix.Q6serGen.resetEntryPt =
      resetCellsR 2
    simp only [List.map_append, Tile.Construction.Prefix.Q6serGen.resetLowerMid_points,
        Tile.Construction.Prefix.Q6serGen.resetWest_points,
      Tile.Construction.Prefix.Q6serGen.resetMfork_points, resetCellsR]
  | 3, _ => by
    change (resetHead p).map Tile.Construction.Prefix.Q6serGen.resetEntryPt = resetCellsR 3
    simp only [Tile.Construction.Prefix.Q6serGen.resetHead_points, resetCellsR]
  | _ + 4, h => absurd h (by omega)

/-- No cell of a reset piece, read from its source path, meets a RET class in a RESET/RET
contact. -/
theorem reset_ret_rule : ∀ (g : Fin 4) (k : Fin 7),
    (resetCellsR g).all (fun u =>
      (retClassR k).all (fun r => !decide (ResetBad g k u r))) = true := by
  decide +kernel

theorem reset_ret_checked (p : Parity) (g : Fin 4) (k : Fin 7) :
    (resetClassCells p g).all (fun u =>
      (retClass k).all (fun r => !decide (ResetBad g k u r))) = true := by
  rw [retClass_eq, resetClassCells_eq p g g.isLt]
  exact reset_ret_rule g k

/-- The low RET cells as the rule builds them: the B period, BSTOP and the `C'` entry cell,
read off their corner polylines (`Tile.Construction.Return.WinnerReturnForced.bPCells_eq`,
`bstopCells_eq`). -/
theorem lowCells_eq_rule :
    Tile.Construction.Prefix.ReaderRetMiss.lowCells = bPCellsR ++ bstopCellsR ++ [cprimeCellR] := by
  rw [Tile.Construction.Prefix.ReaderRetMiss.lowCells, bPCells_eq, bstopCells_eq, cprimeIn_cellR]

/-- No chain cell, read from the turning points of its template, meets a low RET cell, read
from the RET corners, in a CHAIN/RET contact. -/
theorem chain_ret_rule (k : CKind) :
    (Tile.Geometry.Segments.polyline (chainTurns k)).all (fun u =>
      (bPCellsR ++ bstopCellsR ++ [cprimeCellR]).all (fun r =>
        !decide (u.2.1 = 17 + r.2.1 ∧ u.2.2 = r.2.2 - 14 ∧
          (r.1 - u.1) % 32 = 0))) = true := by
  cases k <;> decide +kernel

theorem chain_ret_checked (k : CKind) :
    (cellsK k).all (fun u => Tile.Construction.Prefix.ReaderRetMiss.lowCells.all (fun r =>
      !decide (u.2.1 = 17 + r.2.1 ∧ u.2.2 = r.2.2 - 14 ∧
        (r.1 - u.1) % 32 = 0))) = true := by
  rw [cellsK_poly, lowCells_eq_rule]
  exact chain_ret_rule k

theorem probe_cell_ne_ret
    (C M m i j : ℕ) (hi : i ≤ m) (hj : j ≤ M + 1)
    (g : Fin 8) (u : RC) (hu : u ∈ pgCells g)
    (q : Position 3)
    (hq0 : q 0 = 32 * ((C : ℤ) + 1) - 32 * j + u.1)
    (hq1 : q 1 = 17 * ((i : ℤ) + 1) + u.2.1)
    (hq2 : q 2 = -14 + u.2.2)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    q ≠ Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨k, a, r, hr, rfl, ha⟩ := ret_classify hc
  intro he
  have h0 := congrArg (fun q : Position 3 => q 0) he
  have h1 := congrArg (fun q : Position 3 => q 1) he
  have h2 := congrArg (fun q : Position 3 => q 2) he
  rw [hq0] at h0
  rw [hq1] at h1
  rw [hq2] at h2
  simp only [Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at h0 h1 h2
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp (probe_ret_checked g k) u hu) r hr
  have hn : ¬ ProbeBad k u r := by
    intro hb
    simpa [hb] using hs
  apply hn
  have hi' : (i : ℤ) ≤ m := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ (M : ℤ) + 1 := by exact_mod_cast hj
  fin_cases k <;>
    norm_num [ProbeBad, retRange, retAnchor, addCell, aAnchor, bAnchor]
      at ha h0 h1 h2 ⊢ <;>
    first | omega | (repeat' constructor <;> omega)

theorem reset_cell_ne_ret
    (C M m i : ℕ) (hi : i < m)
    (p : Parity) (g : Fin 4) (a : ℤ) (u : RC)
    (hu : u ∈ resetClassCells p g)
    (hcol : resetColumn (M + 1) g a)
    (q : Position 3)
    (hq0 : q 0 = 32 * ((C : ℤ) + 1) + 32 * a + u.1)
    (hq1 : q 1 = 17 * ((i : ℤ) + 1) + u.2.1)
    (hq2 : q 2 = -14 + u.2.2)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    q ≠ Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨k, aR, r, hr, rfl, ha⟩ := ret_classify hc
  intro he
  have h0 := congrArg (fun q : Position 3 => q 0) he
  have h1 := congrArg (fun q : Position 3 => q 1) he
  have h2 := congrArg (fun q : Position 3 => q 2) he
  rw [hq0] at h0
  rw [hq1] at h1
  rw [hq2] at h2
  simp only [Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at h0 h1 h2
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp (reset_ret_checked p g k) u hu) r hr
  have hn : ¬ ResetBad g k u r := by
    intro hb
    simpa [hb] using hs
  apply hn
  have hi' : (i : ℤ) < m := by exact_mod_cast hi
  fin_cases k <;> fin_cases g <;>
    norm_num [ResetBad, retRange, retAnchor, resetColumn,
      addCell, aAnchor, bAnchor] at ha hcol h0 h1 h2 ⊢ <;>
    first | omega | (repeat' constructor <;> omega)

theorem chain_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ (walkMoves C M).map (Move.toPlacement S))
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  have hy := Tile.Construction.Intake.ProbeTailApexWriteSeparation.chain_y S C M pl hpl
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl
  have hmem : mv.1 ∈ (walkMoves C M).map Prod.fst := List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨part, _, hp⟩ := mem_route hmem
  rw [pm_fst] at hp
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hp
  intro heq
  change mv.1 = _ at heq
  have h0 := congrArg (fun q : Position 3 => q 0) (he.trans heq)
  have h1 := congrArg (fun q : Position 3 => q 1) (he.trans heq)
  have h2 := congrArg (fun q : Position 3 => q 2) (he.trans heq)
  simp only [cp, Tile.Construction.Chain.Chain.cellPos_zero,
      Tile.Construction.Chain.Chain.cellPos_one,
    Tile.Construction.Chain.Chain.cellPos_two, Tile.Construction.Chain.Chain.addCell, col,
    Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rcases Tile.Construction.Prefix.ReaderRetMiss.ret_high_or_low hm hc with hh | hl
  · have hy' : mv.1 1 ≤ 25 := hy
    rw [← he] at hy'
    simp only [cp, Tile.Construction.Chain.Chain.cellPos_one,
      Tile.Construction.Chain.Chain.addCell, col, zero_add, Matrix.tail_cons, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hy'
    omega
  · have hs := List.all_eq_true.mp
      (List.all_eq_true.mp (chain_ret_checked part.1) u hu) c hl
    have hb : u.2.1 = 17 + c.2.1 ∧
        u.2.2 = c.2.2 - 14 ∧ (c.1 - u.1) % 32 = 0 := by omega
    simpa [hb] using hs

theorem probe_row_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (hi : i ≤ m)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  rw [probeWord_eq_cons_tail] at hpl
  obtain ⟨j, hj, g, u, hu, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.probe_schedule_cell S C M ds i pl hpl
  have hlen' := tail_length_of_coupling M ds hlen i
  have hcoords := Tile.Construction.Intake.ProbeTailApexWriteSeparation.row_coords C M ds hlen i
      (-(j : ℤ)) u
  apply probe_cell_ne_ret C M m i j hi (by omega) g u hu pl.position
  · rw [he, hcoords.1]
    ring
  · rw [he]
    exact hcoords.2.1
  · rw [he]
    exact hcoords.2.2
  · exact hc

theorem reset_row_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (hi : i < m)
    (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨pl0, hp0, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨g, a, u, hu, hcol, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.reset_schedule_cell S (rowParity i)
      (probeTail ds i).length pl0 hp0
  have hlen' := tail_length_of_coupling M ds hlen i
  rw [hlen'] at hcol
  have hcoords := Tile.Construction.Intake.ProbeTailApexWriteSeparation.row_coords C M ds hlen i a u
  change Position.translate (rowOffset C M ds i) pl0.position ≠ _
  rw [he]
  exact reset_cell_ne_ret C M m i hi (rowParity i) g a u hu hcol _ 
    hcoords.1 hcoords.2.1 hcoords.2.2 c hc

theorem entry_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hm : 1 ≤ m)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    ∀ i : ℕ, i ≤ m → ∀ pl ∈ entrySchedule S C M ds i,
      pl.position ≠
        Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c)
  | 0, _, pl, hp => chain_ne_ret S C M m hm pl hp c hc
  | i + 1, hi, pl, hp => by
      rcases List.mem_append.mp hp with hp | hr
      · exact entry_ne_ret S C M m ds hlen hm c hc i (by omega) pl hp
      · rcases List.mem_append.mp hr with hp | hr
        · exact probe_row_ne_ret S C M m ds hlen i (by omega) pl hp c hc
        · exact reset_row_ne_ret S C M m ds hlen i (by omega) pl hr c hc

/-- The original complete P5 chronology misses every RET route entry,
including the C-prime entry. All rows and columns remain symbolic. -/
theorem complete_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (hm : 1 ≤ val ds)
    (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (M + 1) (val ds) ++ [cprimeIn]) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M)
          (cellPos en.cell) := by
  have hc : en.cell ∈ cellsWA (M + 1) (val ds) ++ cellsWB (val ds) := by
    rw [← walk_cells]
    exact List.mem_map.mpr ⟨en, hen, rfl⟩
  rcases List.mem_append.mp hpl with he | hp
  · exact entry_ne_ret S C M (val ds) ds hlen hm en.cell hc
      (val ds) le_rfl pl he
  · exact probe_row_ne_ret S C M (val ds) ds hlen (val ds) le_rfl pl hp en.cell hc

end Tile.Construction.Intake.ProbeTailRetSeparation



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

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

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

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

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

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

/-- A complete-chronology placement misses every RET site. -/
theorem completeS_ne_ret (context : ReceiverContext code)
    {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed)
        context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    context.place pl.position ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
      pl.position)
    hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  intro h
  have hq := place_inj context h
  have hval := Tile.Construction.Intake.TailRuns.val_seedProbe code.tiles.length
  apply Tile.Construction.Intake.ProbeTailRetSeparation.complete_ne_ret
      Tile.Construction.Native.ProbeTailLawU.refP5 _ _ _
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling code.tiles.length)
    (by rw [hval]; exact height_pos code.tiles.length) pl0 hpl0 en
    (by rw [hval]; exact List.mem_append_left _ hen)
  exact hpos.trans hq

theorem probe_ne_ret_proof (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.probe row index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ((context.probeMoves hcode hseed row).get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
        context.probe_eq,
    receiverProbe_eq] at hmem
  exact completeS_ne_ret context hmem en hen

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.OwnIntakeRet in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY) in
open Tile.Construction.Chain.RetentionCommit (at_) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Prefix.ReaderRetFrame (retBase) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.RetNativeJ in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)),
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.probe row index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) :=
  @Tile.Construction.Intake.OwnIntakeRet.probe_ne_ret_proof
end
