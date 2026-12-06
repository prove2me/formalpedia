-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixDeep.delivery_deep
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:11:44.8738+00:00
-- url     : https://prove2.me/submissions/e62641b2-874a-4e47-b020-116d0d94ddc4

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Definitions.hex_b4.hex_98.Def_Tile_Construction_Intake_DispEnvTail
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_79.hex_20.Def_Tile_Construction_Passes_Fup_SeamTables
import Definitions.hex_09.hex_a8.Def_Tile_Construction_Dispatch_Cube
import Definitions.hex_a6.hex_0b.Def_Tile_Construction_Return_RetSep
import Mathlib.Tactic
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.List.Chain
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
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
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic.NormNum.Result
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.SDiff
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Logic.Function.Iterate
import Init.Data.List.BasicAux
import Init.Util
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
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
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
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
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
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

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

theorem mem_shearBoxes {S : List (Pt × Pt)} {bx b : Pt × Pt} (hbx : bx ∈ S)
    (hb : b ∈ lowB bx ++ upB bx ++ brB bx) : b ∈ shearBoxes S :=
  List.mem_flatMap.mpr ⟨bx, hbx, hb⟩

/-- A shifted cell of a box lies in its lower or upper part. -/
theorem shP_mem {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 (shP q) := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_cases hy : 13 ≤ q.2.1
  · have hc : 13 ≤ max bx.1.2.1 bx.2.2.1 := by omega
    refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
    · simp [upB, hc]
    · simp only [InBox, shP, if_pos hy]
      omega
  · have hc : min bx.1.2.1 bx.2.2.1 ≤ 12 := by omega
    refine ⟨((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2)), ?_, ?_⟩
    · simp [lowB, hc]
    · simp only [InBox, shP, if_neg hy]
      omega

/-- A bridge cell at the cell `q` of a box (`q` on row `12` or `13`, `z` within `7` above `q`)
lies in the bridge region of the box. -/
theorem bridge_mem {bx : Pt × Pt} {q c : Pt} (h : InBox bx.1 bx.2 q)
    (hy : q.2.1 = 12 ∨ q.2.1 = 13) (hx : c.1 = q.1) (hcy : c.2.1 = q.2.1)
    (hz : q.2.2 ≤ c.2.2 ∧ c.2.2 ≤ q.2.2 + 7) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 c := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 := by omega
  refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
  · simp [brB, hc]
  · simp only [InBox]
    omega

/-- The bridge cells of an upward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_up_cells {prev cur c : Pt} (hp : prev.2.1 < 13) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) true) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  have hp' : ¬ 13 ≤ prev.2.1 := by omega
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp'] <;> omega

/-- The bridge cells of a downward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_down_cells {prev cur c : Pt} (hp : 13 ≤ prev.2.1) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) false) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp] <;> omega

/-- The shear after a covered cell `prev`, along a path whose crossings are unit `y`-steps. -/
theorem covers_shearGo (S : List (Pt × Pt)) :
    ∀ (rest : List Pt) (prev : Pt), List.IsChain Step (prev :: rest) →
      (∀ q ∈ prev :: rest, ∃ bx ∈ S, InBox bx.1 bx.2 q) →
      Covers (shearGo prev (shP prev) rest) (shearBoxes S)
  | [], prev, _, hS => by
    intro c hc
    simp only [shearGo, List.mem_singleton] at hc
    subst hc
    obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b, hb, hb'⟩ := shP_mem hin
    exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
  | cur :: rest, prev, hch, hS => by
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := covers_shearGo S rest cur hrest
      (fun q hq => hS q (List.mem_cons.mpr (Or.inr hq)))
    have hprev : ∃ b ∈ shearBoxes S, InBox b.1 b.2 (shP prev) := by
      obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨b, hb, hb'⟩ := shP_mem hin
      exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
    obtain ⟨bc, hbc, hinc⟩ :=
      hS cur (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    intro c hc
    unfold shearGo at hc
    by_cases hu : crossUp prev cur = true
    · rw [if_pos hu, List.mem_append, List.mem_cons] at hc
      obtain ⟨-, hz, hy⟩ := hstep.1 hu
      rcases hc with (hc | hc) | hc
      · subst hc; exact hprev
      · have hp : prev.2.1 < 13 := by
          simp only [crossUp, decide_eq_true_eq] at hu
          exact hu.1
        obtain ⟨e1, e2, e3, e4⟩ := bridge_up_cells hp hz hc
        obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inr hy) e1 e2 ⟨e3, e4⟩
        exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
      · exact ih c hc
    · rw [if_neg hu] at hc
      by_cases hd : crossDown prev cur = true
      · rw [if_pos hd, List.mem_append, List.mem_cons] at hc
        obtain ⟨-, hz, hy⟩ := hstep.2 hd
        rcases hc with (hc | hc) | hc
        · subst hc; exact hprev
        · have hp : 13 ≤ prev.2.1 := by
            simp only [crossDown, decide_eq_true_eq] at hd
            exact hd.1
          obtain ⟨e1, e2, e3, e4⟩ := bridge_down_cells hp hz hc
          obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inl hy) e1 e2 ⟨e3, e4⟩
          exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
        · exact ih c hc
      · rw [if_neg hd, List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hprev
        · exact ih c hc

/-- **A sheared path is covered by the sheared boxes** of a cover of the path, when its
crossings of the cut are unit `y`-steps. -/
theorem covers_shear {L : List Pt} {S : List (Pt × Pt)} (hch : List.IsChain Step L)
    (hS : Covers L S) : Covers (shear L) (shearBoxes S) := by
  cases L with
  | nil => intro c hc; simp [shear] at hc
  | cons a rest => exact covers_shearGo S rest a hch hS

/-- A unit step is a `Step`. -/
theorem step_of_unit {a b : Pt}
    (h : (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 1 = b.2.2 ∨ b.2.2 + 1 = a.2.2))) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega

theorem step_of_cutAdj {a b : Pt} (h : CutAdj a b) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mpr hu.2
      omega
    · exact ⟨h1, h2, by omega⟩
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mp hd.1
      omega
    · exact ⟨h1, h2, by omega⟩

theorem isChain_step {L : List Pt} (h : List.IsChain CutAdj L) : List.IsChain Step L :=
  h.imp fun _ _ hab => step_of_cutAdj hab

theorem cutAdj_above {a b : Pt} (ha : 13 ≤ a.2.1) (hb : 13 ≤ b.2.1) : CutAdj a b :=
  Or.inl ⟨fun _ => hb, fun _ => ha⟩

theorem cutAdj_below {a b : Pt} (ha : a.2.1 ≤ 12) (hb : b.2.1 ≤ 12) : CutAdj a b :=
  Or.inl ⟨fun h => by omega, fun h => by omega⟩

/-- A chain from a relation that holds between any two members. -/
theorem isChain_of_forall {α : Type} {R : α → α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L, R a b) → List.IsChain R L
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h a (by simp) b (by simp)) (isChain_of_forall (b :: rest) ?_)
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A path above the cut. -/
theorem isChain_above (L : List Pt) (h : ∀ a ∈ L, 13 ≤ a.2.1) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_above (h a ha) (h b hb)

/-- A path below the cut. -/
theorem isChain_below (L : List Pt) (h : ∀ a ∈ L, a.2.1 ≤ 12) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_below (h a ha) (h b hb)

/-- A vertical run upwards. -/
theorem isChain_up (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
    dsimp only
    omega

/-- A vertical run downwards. -/
theorem isChain_down (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inr ?_⟩
    dsimp only
    omega

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

/-- A vertical run upwards, indexed by `Fin n`. -/
theorem isChain_upF (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact isChain_up x y0 z n

/-- **Chains over a `flatMap`**: each block a chain, every cell of a block related to every
cell of the next block. -/
theorem isChain_flatMap {α β : Type} {R : β → β → Prop} (g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, g a ≠ [] ∧ List.IsChain R (g a)) →
      List.IsChain (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y) l →
        List.IsChain R (l.flatMap g)
  | [], _, _ => by simp
  | [a], h, _ => by simpa using (h a (by simp)).2
  | a :: b :: rest, h, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_flatMap g (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    rw [List.flatMap_cons]
    refine List.isChain_append.mpr ⟨(h a (by simp)).2, ih, fun x hx y hy => ?_⟩
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (h b (by simp)).1] at hy
    exact hab x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)

/-- The first element of a `flatMap`. -/
theorem head?_flatMap_of {α β : Type} (g : α → List β) (l : List α) (a : α)
    (hl : l.head? = some a) (hg : g a ≠ []) : (l.flatMap g).head? = (g a).head? := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hg]

/-- The last element of a `flatMap`. -/
theorem getLast?_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → g a ≠ [] →
      (l.flatMap g).getLast? = (g a).getLast?
  | [], _, hl, _ => by simp at hl
  | [x], a, hl, hg => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp
  | x :: y :: rest, a, hl, hg => by
    have hl' : (y :: rest).getLast? = some a := hl
    have ih := getLast?_flatMap_of g (y :: rest) a hl' hg
    rw [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_eq_some_getLast hg]
    rfl

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-- The last element of an append lies in its nonempty right part. -/
theorem mem_of_getLast?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₂ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).getLast?) : x ∈ l₂ := by
  rw [getLast?_append_some (List.getLast?_eq_some_getLast h)] at hx
  rw [Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  exact List.getLast_mem h

theorem head?_finRange {n : ℕ} (h : 0 < n) : (List.finRange n).head? = some ⟨0, h⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.head?_cons]
    exact congrArg some (Fin.ext (by simp))

theorem getLast?_finRange {n : ℕ} (h : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ_last, getLast?_append_some (a := Fin.last k) (by simp)]
    exact congrArg some (Fin.ext (by simp))

theorem nsP_side {Y : ℤ} (hY : 14 ≤ Y) (q : Pt) : (13 ≤ (nsP Y q).2.1 ↔ 13 ≤ q.2.1) := by
  simp only [nsP]
  split_ifs <;> omega

theorem nsP_cutAdj {Y : ℤ} (hY : 14 ≤ Y) {a b : Pt} (h : CutAdj a b) :
    CutAdj (nsP Y a) (nsP Y b) := by
  by_cases hs : (13 ≤ a.2.1 ↔ 13 ≤ b.2.1)
  · refine Or.inl ?_
    rw [nsP_side hY, nsP_side hY]
    exact hs
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h hs
    · have ha : a.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      have hb : b.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      refine Or.inr ?_
      simp only [nsP, if_neg (show ¬ Y ≤ a.2.1 by omega), if_neg (show ¬ Y ≤ b.2.1 by omega),
        add_zero]
      exact ⟨h1, h2, h3⟩

/-- **North shift with bridge cells keeps a cut-adjacent chain**: every cell moved by `nsP Y`
(`Y ≥ 14`), cells above the cut inserted before or after a cell at `y ≥ 14`. -/
theorem isChain_ins {α : Type} {Y : ℤ} (hY : 14 ≤ Y) (v : α → Pt)
    (pre post : α → List Pt)
    (hins : ∀ a, pre a ++ post a ≠ [] → 14 ≤ (v a).2.1)
    (hup : ∀ a, ∀ d ∈ pre a ++ post a, 13 ≤ d.2.1) (l : List α)
    (h : List.IsChain (fun a b => CutAdj (v a) (v b)) l) :
    List.IsChain CutAdj (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) := by
  have hblk : ∀ a, ∀ x ∈ pre a ++ nsP Y (v a) :: post a,
      x = nsP Y (v a) ∨ (13 ≤ x.2.1 ∧ 14 ≤ (v a).2.1) := by
    intro a x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hne : pre a ++ post a ≠ [] := by
        intro he
        rw [List.append_eq_nil_iff] at he
        rw [he.1] at hx
        simp at hx
      exact Or.inr ⟨hup a x (List.mem_append_left _ hx), hins a hne⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · exact Or.inl hx
      · have hne : pre a ++ post a ≠ [] := by
          intro he
          rw [List.append_eq_nil_iff] at he
          rw [he.2] at hx
          simp at hx
        exact Or.inr ⟨hup a x (List.mem_append_right _ hx), hins a hne⟩
  have hsh : ∀ q : Pt, 13 ≤ q.2.1 → 13 ≤ (nsP Y q).2.1 := fun q hq => (nsP_side hY q).mpr hq
  apply isChain_flatMap
  · intro a _
    refine ⟨by simp, isChain_of_forall _ fun x hx y hy => ?_⟩
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk a y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact Or.inl Iff.rfl
    · rw [hx']
      exact cutAdj_above (hsh _ (by omega)) hy1
    · rw [hy']
      exact cutAdj_above hx1 (hsh _ (by omega))
    · exact cutAdj_above hx1 hy1
  · refine h.imp fun a b hab x hx y hy => ?_
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk b y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact nsP_cutAdj hY hab
    · have hva : 13 ≤ (v a).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mpr (by omega)
        · omega
      rw [hx']
      exact cutAdj_above (hsh _ hva) hy1
    · have hvb : 13 ≤ (v b).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mp (by omega)
        · omega
      rw [hy']
      exact cutAdj_above hx1 (hsh _ hvb)
    · exact cutAdj_above hx1 hy1

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

end Tile.Geometry.Shear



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

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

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

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

/-- The eight fixed reader roles satisfy the station boundary clauses. -/
theorem reader_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ readerPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (p : Parity) (next : Tile.Construction.Passes.Fan.Core.State)
    (q : PhysicalMove 3 Label) (hq : q ∈ guidePiece p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

theorem excursionPoint_x_bounds :
    ∀ (w : Output) (i : Fin (excursionPoints w).length),
      2 ≤ (excursionPoint w i).1 ∧ (excursionPoint w i).1 ≤ 4 := by
  decide

theorem excursion_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ excursionPiece p s b) :
    2 ≤ q.1 0 ∧ q.1 0 ≤ 4 := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact excursionPoint_x_bounds (output s b) i

theorem rawStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ rawStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | false =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | true =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | false =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | true =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStorePiece p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (output s b).1 := by
    cases (output s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

theorem nativeReturnPath_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPath p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (output s b).1 i
  by_cases hc : crossesDown p (output s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeReturnPiece p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a
      simp [pos]

theorem nativeStation_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ nativeStationPiece p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hpre' | hexcursion
    · rcases List.mem_append.mp hpre' with hreader | hstore
      · exact reader_geometry p s b q hreader
      · have hx := nativeStore_x_bounds p s b q hstore
        refine ⟨hx.1, by omega, ?_, ?_⟩
        · intro hlow
          exact nativeStore_low_face p s b q hstore hlow
        · intro hhigh
          omega
    · have hx := excursion_x_bounds p s b q hexcursion
      refine ⟨by omega, by omega, by omega, by omega⟩
  · have hx := nativeReturn_x_bounds p s b q hreturn
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem template_geometry (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ (fanDriver p).template s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry p s b q hnative
    · exact guide_geometry p (nextState s b) q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_chain polyline_last)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

/-- Through aligned corners, the crossings of the shear cut are unit `y`-steps. -/
theorem step_chain {xs : List Pt} (h : List.IsChain Aligned xs) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs) :=
  (polyline_chain xs h).imp fun _ _ hab => Tile.Geometry.Shear.step_of_unit hab

/-- The same with one more cell `d` after the last corner `c`. -/
theorem step_chain_append {xs : List Pt} {c d : Pt} (h : List.IsChain Aligned xs)
    (hl : xs.getLast? = some c) (hd : Tile.Geometry.Shear.Step c d) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs ++ [d]) := by
  rw [List.isChain_append]
  refine ⟨step_chain h, .singleton d, ?_⟩
  intro x hx y hy
  rw [polyline_last xs h, hl] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
  subst hx
  subst hy
  exact hd

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InBox)

open Tile.Geometry.Shear (shear shearBoxes covers_shear)

open Tile.Construction.Passes.Lift.PolylineShear (covers_polyline step_chain step_chain_append isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eT_cells :
    eT.map EntR.c =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline tailCR ++ [(31, 8, 5)]) := by
  rw [eT, annotateR_cells, TR, shearMovesR_cells, List.map_append, tailPieceR, serialPieceR_cells]
  all_goals rfl

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

theorem coverT : Covers (eT.map EntR.c) boxT := by
  rw [eT_cells]
  exact covers_shear
    (step_chain_append (c := (32, 8, 5)) (isChain_of_alignedB _ (by decide)) rfl (by decide))
    ((covers_polyline tailCR).append (covers_single _))

theorem coverLo (first : Bool) : Covers ((eLo first).map EntR.c) (boxLo first) := by
  rw [eLo_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by cases first <;> decide)))
    (covers_polyline _)

theorem coverH : Covers (eH.map EntR.c) boxH := by
  rw [eH_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by decide))) (covers_polyline _)

theorem coverW : Covers (eW.map EntR.c) boxW := by
  rw [eW, annotateR_cells, WR, List.map_append, westPieceR, List.map_map]
  refine Covers.append ?_ (covers_single _)
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hi := i.isLt
  refine ⟨((29, 8, 5), (0, 8, 5)), by simp, ?_⟩
  show InBox (29, 8, 5) (0, 8, 5) (31 - 2 - ((i.val : ℕ) : ℤ), 8, 5)
  simp only [InBox]
  omega

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes covers_single inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

theorem storeY_ge (w : Bool) : 16 ≤ sourceStoreY w := by cases w <;> decide

theorem reader_below (b : Bool) : ∀ q ∈ readerC b, q.2.1 ≤ 12 := by
  cases b <;> decide

theorem start_below (p : Parity) (b : Bool) : ∀ q ∈ startC p b, q.2.1 ≤ 12 := by
  cases p <;> cases b <;> decide

theorem term_above (p : Parity) (w : Bool) : ∀ q ∈ termC p w, 13 ≤ q.2.1 := by
  cases p <;> cases w <;> decide

theorem lo_below (p : Parity) : ∀ q ∈ loC p, q.2.1 ≤ 12 := by
  cases p <;> decide

theorem guidePoints_eq :
    Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
      Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCorners := rfl

theorem mem_guidePoints (i : Fin 63) :
    thisPoint i ∈ Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
  unfold thisPoint Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
  exact List.getElem_mem ..

theorem cover_guide : Covers guideC (pieceBoxes guideCorners) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have h := mem_guidePoints i
  rw [guidePoints_eq] at h
  exact Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners _ h

theorem guide_below : ∀ q ∈ guideC, q.2.1 ≤ 12 := by
  intro q hq
  have h := Tile.Geometry.Segments.region_of_covers cover_guide
    (x0 := 7) (x1 := 31) (y0 := 1) (y1 := 9) (z0 := 0) (z1 := 7) (by decide) q hq
  unfold Tile.Geometry.Segments.InReg at h
  omega

theorem guideC_ne : guideC ≠ [] := by
  simp [guideC]

/-- The first source store move. -/
theorem rawStore_head (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).head? = some (pos 0 (sourceStartY b) 0, t) :=
  ⟨Tile.Construction.Passes.Lift.Lift1J.startTileL p b, rfl⟩

/-- The last source store move. -/
theorem rawStore_last (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).getLast? = some (pos 2 (sourceStoreY w) 0, t) := by
  cases p <;>
    exact ⟨_, by
      rw [rawStorePieceL]
      simp only [List.getLast?_append]
      rfl⟩

theorem pos_ne_z {a b c a' b' c' : ℤ} (h : c ≠ c') : pos a b c ≠ pos a' b' c' := by
  intro he
  have h2 := congrFun he 2
  exact h h2

theorem store_head_below (p : Parity) (b w : Bool) :
    ∀ y ∈ (storeC p b w).head?, y.2.1 ≤ 12 := by
  obtain ⟨t, ht⟩ := rawStore_head p b w
  intro y hy
  rw [storeC, head?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hy
  have hpre : preS p w (pos 0 (sourceStartY b) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  change sourceStartY b + (if sourceStoreY w ≤ sourceStartY b then 1 else 0) ≤ 12
  cases b <;> cases w <;> decide

theorem store_last_above (p : Parity) (b w : Bool) :
    ∀ x ∈ (storeC p b w).getLast?, 13 ≤ x.2.1 := by
  obtain ⟨t, ht⟩ := rawStore_last p b w
  intro x hx
  rw [storeC, getLast?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hx
  have hpre : preS p w (pos 2 (sourceStoreY w) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def,
    Option.some.injEq] at hx
  rw [← hx]
  change 13 ≤ sourceStoreY w + (if sourceStoreY w ≤ sourceStoreY w then 1 else 0)
  cases w <;> decide

theorem returnPoints_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

theorem ret_head_above (p : Parity) (w : Bool) :
    ∀ y ∈ (retC p w).head?, 13 ≤ y.2.1 := by
  intro y hy
  rw [retC, head?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (head?_finRange (returnPoints_pos p w)) (by simp)] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  have h0 : (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 = sourceStoreY w := by
    cases p <;> cases w <;> rfl
  change 13 ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 +
    (if sourceStoreY w ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 then 1 else 0)
  rw [h0]
  have := storeY_ge w
  split_ifs <;> omega

theorem ret_last_below (p : Parity) (w : Bool) :
    ∀ x ∈ (retC p w).getLast?, x.2.1 ≤ 12 := by
  intro x hx
  rw [retC, getLast?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (getLast?_finRange (returnPoints_pos p w)) (by simp)] at hx
  have hc : crossesDown p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = false := by
    cases p <;> cases w <;> rfl
  have h1 : (returnPoint p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩).2.1 = 1 := by
    cases p <;> cases w <;> rfl
  have hpost : postR p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = [] := by
    unfold postR
    rw [hc]
    rfl
  rw [hpost] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  simp only [nsP]
  rw [h1]
  have := storeY_ge w
  split_ifs <;> omega

theorem chain_rawStore (p : Parity) (b w : Bool) :
    List.IsChain CutAdj (startC p b ++ runC p b w ++ termC p w) := by
  have hn : 0 < northRunCount b w := by cases b <;> cases w <;> decide
  have hrunH : (runC p b w).head? = some (storeX p, sourceStartY b + 1 + 0, 2) := by
    rw [runC, List.head?_map, head?_finRange hn]
    rfl
  have hrunL : (runC p b w).getLast? =
      some (storeX p, sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ), 2) := by
    rw [runC, List.getLast?_map, getLast?_finRange hn]
    rfl
  have hstartL : (startC p b).getLast? = some (storeX p, sourceStartY b, 2) := by
    rw [startC]
    exact getLast?_append_some rfl
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_below _ (start_below p b),
    isChain_upF (storeX p) (sourceStartY b + 1) 2 (northRunCount b w), fun x hx y hy => ?_⟩,
    isChain_above _ (term_above p w),
    fun x hx y hy => ?_⟩
  · rw [hstartL, Option.mem_def, Option.some.injEq] at hx
    rw [hrunH, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · rw [getLast?_append_some hrunL, Option.mem_def, Option.some.injEq] at hx
    refine cutAdj_above ?_ (term_above p w y (List.mem_of_mem_head? hy))
    rw [← hx]
    change 13 ≤ sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ)
    cases b <;> cases w <;> decide

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.evenReturnPoints w =
      ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)] else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.oddReturnPoints w =
      ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.oddReturnPoints
  simp only [map_bind_cast]

theorem returnPoints_even (w : Bool) :
    returnPoints .even w = Tile.Construction.Passes.Delay.Return.evenReturnPoints w := rfl

theorem returnPoints_odd (w : Bool) :
    returnPoints .odd w = Tile.Construction.Passes.Delay.Return.oddReturnPoints w := rfl

/-- A path `A ++ D ++ B`: `A` above the cut ending above, `D` a run whose first cell is above and
whose last cell is below, `B` below the cut. -/
theorem chain_ADB {A D B : List Pt} (hA : ∀ q ∈ A, 13 ≤ q.2.1) (hD : List.IsChain CutAdj D)
    (hB : ∀ q ∈ B, q.2.1 ≤ 12) {d₀ d₁ : Pt} (h0 : D.head? = some d₀)
    (h1 : D.getLast? = some d₁)
    (h0' : 13 ≤ d₀.2.1) (h1' : d₁.2.1 ≤ 12) : List.IsChain CutAdj (A ++ D ++ B) := by
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_above A hA, hD,
    fun x hx y hy => ?_⟩, isChain_below B hB, fun x hx y hy => ?_⟩
  · rw [h0, Option.mem_def, Option.some.injEq] at hy
    rw [hy] at h0'
    exact cutAdj_above (hA x (List.mem_of_getLast? hx)) h0'
  · rw [getLast?_append_some h1, Option.mem_def, Option.some.injEq] at hx
    rw [hx] at h1'
    exact cutAdj_below h1' (hB y (List.mem_of_mem_head? hy))

theorem chain_return (p : Parity) (w : Bool) : List.IsChain CutAdj (returnPoints p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 3 17 3 17) (by decide)
      (d₀ := (3, 17, 3)) (d₁ := (3, 1, 3)) (by decide) (by decide) (by decide) (by decide)
  · rw [returnPoints_odd, odd_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 5 18 3 18) (by decide)
      (d₀ := (5, 18, 3)) (d₁ := (5, 1, 3)) (by decide) (by decide) (by decide) (by decide)

theorem finRange_returnPoint (p : Parity) (w : Bool) :
    (List.finRange (returnPoints p w).length).map (returnPoint p w) = returnPoints p w := by
  first
    | exact List.finRange_map_get (returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [returnPoint])

theorem mem_postR {p : Parity} {w : Bool} {i : Fin (returnPoints p w).length} {d : Pt}
    (hd : d ∈ postR p w i) :
    crossesDown p w i = true ∧ d = (if p = .odd then 5 else 3, sourceStoreY w, 3) := by
  unfold postR at hd
  cases hc : crossesDown p w i
  · rw [hc] at hd
    simp at hd
  · rw [hc] at hd
    exact ⟨rfl, List.mem_singleton.mp hd⟩

theorem chain_store (p : Parity) (b w : Bool) : List.IsChain CutAdj (storeC p b w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) cellL (preS p w) (fun _ => []) ?_ ?_ _ ?_
  · intro m hm
    simp only [List.append_nil, preS] at hm
    split_ifs at hm with h
    · change 14 ≤ m.1 1
      rw [h]
      change 14 ≤ sourceStoreY w
      omega
    · exact absurd rfl hm
  · intro m d hd
    simp only [List.append_nil, preS] at hd
    split_ifs at hd
    · rw [List.mem_singleton] at hd
      rw [hd]
      change 13 ≤ sourceStoreY w
      omega
    · simp at hd
  · have h := chain_rawStore p b w
    rw [← rawStore_cells] at h
    rwa [List.isChain_map] at h

theorem chain_ret (p : Parity) (w : Bool) : List.IsChain CutAdj (retC p w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) (returnPoint p w) (fun _ => []) (postR p w) ?_ ?_ _ ?_
  · intro i hi
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi
    simp only [List.nil_append] at hd
    have h := (mem_postR hd).1
    simp only [crossesDown, decide_eq_true_eq] at h
    have := h.1
    omega
  · intro i d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    change 13 ≤ sourceStoreY w
    omega
  · have h := chain_return p w
    rw [← finRange_returnPoint] at h
    rwa [List.isChain_map] at h

/-- **Every crossing of the cut by the unsheared station is a unit `y`-step.** -/
theorem chain_cells (p : Parity) (b w : Bool) :
    List.IsChain CutAdj ((stationPieceL p b w).map cellL) := by
  rw [cells_eq]
  have hst := chain_store p b w
  have hrt := chain_ret p w
  have hstne : storeC p b w ≠ [] := by
    obtain ⟨t, ht⟩ := rawStore_head p b w
    have hm : nsP (sourceStoreY w) (cellL (pos 0 (sourceStartY b) 0, t)) ∈ storeC p b w := by
      unfold storeC
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? ht, by simp⟩
    exact List.ne_nil_of_mem hm
  have hrtne : retC p w ≠ [] := by
    have hm :
        nsP (sourceStoreY w) (returnPoint p w ⟨0, returnPoints_pos p w⟩) ∈ retC p w := by
      unfold retC
      exact List.mem_flatMap.mpr ⟨⟨0, returnPoints_pos p w⟩, List.mem_finRange _, by simp⟩
    exact List.ne_nil_of_mem hm
  have hloL : (loC p).getLast? = some (7, 1, 0) := by cases p <;> rfl
  -- reader ++ store
  have h1 : List.IsChain CutAdj (readerC b ++ storeC p b w) :=
    List.isChain_append.mpr ⟨isChain_below _ (reader_below b), hst, fun x hx y hy =>
      cutAdj_below (reader_below b x (List.mem_of_getLast? hx)) (store_head_below p b w y hy)⟩
  -- return ++ LO tail
  have h2 : List.IsChain CutAdj (retC p w ++ loC p) :=
    List.isChain_append.mpr ⟨hrt, isChain_below _ (lo_below p), fun x hx y hy =>
      cutAdj_below (ret_last_below p w x hx) (lo_below p y (List.mem_of_mem_head? hy))⟩
  have h3 : List.IsChain CutAdj (readerC b ++ storeC p b w ++ (retC p w ++ loC p)) :=
    List.isChain_append.mpr ⟨h1, h2, fun x hx y hy => by
      rw [getLast?_append_some (List.getLast?_eq_some_getLast hstne)] at hx
      have hx' : x ∈ (storeC p b w).getLast? := by
        rw [List.getLast?_eq_some_getLast hstne]
        exact hx
      exact cutAdj_above (store_last_above p b w x hx')
        (ret_head_above p w y (by
          rw [List.head?_append_of_ne_nil _ hrtne] at hy
          exact hy))⟩
  have h4 : List.IsChain CutAdj
      (readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC) :=
    List.isChain_append.mpr ⟨h3, isChain_below _ guide_below, fun x hx y hy =>
      cutAdj_below
        (by
          rw [getLast?_append_some (getLast?_append_some hloL), Option.mem_def,
            Option.some.injEq] at hx
          rw [← hx]
          decide)
        (guide_below y (List.mem_of_mem_head? hy))⟩
  exact List.isChain_append.mpr ⟨h4, .singleton _, fun x hx y hy => by
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact cutAdj_below (guide_below x (mem_of_getLast?_append guideC_ne hx)) (by decide)⟩

theorem cover_rawStore (p : Parity) (b w : Bool) :
    Covers ((rawStorePieceL p b w).map cellL) (rawStoreB p b w) := by
  rw [rawStore_cells]
  exact ((covers_points _).append (covers_upF _ _ _ _)).append (covers_points _)

theorem cover_return (p : Parity) (w : Bool) : Covers (returnPoints p w) (rawReturnB p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact ((covers_points _).append (covers_down 3 17 3 17)).append (covers_points _)
  · rw [returnPoints_odd, odd_pieces]
    exact ((covers_points _).append (covers_down 5 18 3 18)).append (covers_points _)

theorem cover_store (p : Parity) (b w : Bool) :
    Covers (storeC p b w) ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) := by
  refine covers_ins (sourceStoreY w) cellL (preS p w) (fun _ => []) _ (cover_rawStore p b w) ?_
  intro m _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩
  · simp at hd

theorem cover_ret (p : Parity) (w : Bool) :
    Covers (retC p w) ((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) := by
  refine covers_ins (sourceStoreY w) (returnPoint p w) (fun _ => []) (postR p w) _ ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p w
  · intro i _ d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩

/-- **The unsheared station cells lie in the station boxes.** -/
theorem cover_cells (p : Parity) (b w : Bool) :
    Covers ((stationPieceL p b w).map cellL) (stBoxes p b w) := by
  rw [cells_eq]
  exact ((((covers_points _).append (cover_store p b w)).append
    ((cover_ret p w).append (covers_points _))).append cover_guide).append (covers_single _)

/-- **The station cells lie in the sheared station boxes.** -/
theorem ents_cover (p : Parity) (b w : Bool) :
    Covers ((ents p b w).map Ent.c) (shearBoxes (stBoxes p b w)) := by
  rw [ents_shear]
  exact covers_shear (isChain_step (chain_cells p b w)) (cover_cells p b w)

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH coverT coverLo coverW coverH)

/-- The cells of the reset tail and its fork are covered by `boxT`. -/
theorem coverTR : Covers (TR.map cellR) boxT := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact coverT

/-- The cells of a segment (lower path and west chain) are covered by its boxes. -/
theorem coverSeg (east : Bool) : Covers ((LoR east ++ WR).map cellR) (boxLo east ++ boxW) := by
  rw [List.map_append, ← annotateR_cells (31, 8, 5) (LoR east), ← annotateR_cells (30, 8, 5) WR]
  exact (coverLo east).append coverW

/-- The cells of the head are covered by `boxH`. -/
theorem coverHR : Covers (HR.map cellR) boxH := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact coverH

/-- **The reset tail and its fork** lie in `x ∈ [31, 32]`. -/
theorem TR_slab : ∀ q ∈ TR.map cellR, InReg 31 32 (-1) 25 (-1) 18 q :=
  region_of_covers coverTR (by decide +kernel)

/-- **A segment (lower path and west chain)** lies in `x ∈ [-1, 32]`. -/
theorem seg_slab (east : Bool) :
    ∀ q ∈ (LoR east ++ WR).map cellR, InReg (-1) 32 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSeg east) (by cases east <;> decide +kernel)

/-- **The head** lies in `x ∈ [-3, 1]`. -/
theorem HR_slab : ∀ q ∈ HR.map cellR, InReg (-3) 1 (-1) 25 (-1) 18 q :=
  region_of_covers coverHR (by decide +kernel)

open Tile.Geometry.Shear (shP shear shearGo getLast?_append_some)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

open Tile.Geometry.Segments (covers_single)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells ents_cover stBoxes)

/-- The cells of a station are covered by its sheared boxes. -/
theorem coverSt (p : Parity) (b w : Bool) :
    Covers ((stationL p b w).map cellL) (Tile.Geometry.Shear.shearBoxes (stBoxes p b w)) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_cover p b w

/-- **A station** lies in `x ∈ [-1, 31]`. -/
theorem station_slab (p : Parity) (b w : Bool) :
    ∀ q ∈ (stationL p b w).map cellL, InReg (-1) 31 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSt p b w) (by cases p <;> cases b <;> cases w <;> decide +kernel)

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_shear cells_eq rawStore_cells storeC termC)

open Tile.Geometry.Shear (nsP)

open Tile.Geometry.Shear (crossDown crossUp Step bridge_up_cells bridge_down_cells isChain_step isChain_of_forall isChain_flatMap nsP_side map_finRange_val)

open Tile.Construction.Passes.Lift.Lift1StationShear (chain_cells cover_cells cover_ret cover_guide readerC loC guideC retC startC runC preS reader_below start_below term_above storeY_ge)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem cells_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).map Entry.cell = l.map Entry.cell := by
  rw [shiftEntries_eq_map, List.map_map]
  rfl

theorem mem_shiftEntries {n : ℕ} {l : List Entry} {e : Entry} (h : e ∈ shiftEntries n l) :
    ∃ e' ∈ l, shiftEntry n e' = e := by
  rw [shiftEntries_eq_map] at h
  exact List.mem_map.mp h

/-- A cell fact of every entry transports along the row shift. -/
theorem forall_shiftEntries {n : ℕ} {l : List Entry} {P : Cell → Prop}
    (h : ∀ e ∈ l, P e.cell) : ∀ e ∈ shiftEntries n l, P e.cell := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_shiftEntries he
  exact h e' he'

theorem stationTable_shift (j : Fin 9) (p b : Bool) :
    stationTable j p b = shiftEntries (876 * j.val) (stationTable 0 p b) := by
  obtain ⟨j, hj⟩ := j
  cases p <;> cases b <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem firstTable_shift (j : Fin 9) (p : Bool) :
    firstTable j p = shiftEntries (876 * j.val) (firstTable 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

/-- Placing a typed move by `entOf 0` keeps its cell. -/
theorem cells_entOf0 {α : Type} (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab)
    (L : List (Position 3 × PhysicalTile 3 α)) :
    (L.map (Tile.Construction.Passes.Fup.TypedTables.entOf 0 g)).map Entry.cell =
      L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Tile.Construction.Passes.Fup.TypedTables.entOf,
    Entry.cell, Tile.Construction.Passes.Lift.Lift1J.P3, Int.add_zero]

/-- **The pass-0 station cells are the station's cells.** -/
theorem stationTable_cells0 (p b : Bool) :
    (stationTable 0 p b).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
          Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  cases p <;> cases b
  all_goals exact cells_entOf0 _ _

/-- A pass-0 station cell is a station cell. -/
theorem stationTable_mem0 {p b : Bool} {e : Entry} (he : e ∈ stationTable 0 p b) :
    e.cell ∈ (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  rw [← stationTable_cells0 p b]
  exact List.mem_map_of_mem he

theorem stationTable_extent_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  intro p b e he
  have h := Tile.Construction.Passes.Fup.Cells.station_slab _ b b e.cell (stationTable_mem0 he)
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

theorem stationTable_extent : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 31 := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 31) (stationTable_extent_one p b)

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem prefixTable_shift (j : Fin 9) (p : Bool) :
    prefixTable j p = shiftEntries (876 * j.val) (prefixTable 0 p) := by
  unfold prefixTable
  rw [firstTable_shift j p, shiftEntries_map_shiftX]

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 prefix cells are the reset tail's cells.** -/
theorem prefixTable_cells0 (p : Bool) :
    (prefixTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf (-31) 31 (by decide) _ _
  · exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

/-- A pass-0 cell bound read off a piece slab. -/
theorem slab_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    {x0 x1 y0 y1 z0 z1 : ℤ}
    (hT : T.map Entry.cell = L) (hL : ∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 q) :
    ∀ e ∈ T, Tile.Geometry.Segments.InReg x0 x1 y0 y1 z0 z1 e.cell := by
  intro e he
  exact hL _ (hT ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

theorem segTable_x_one : ∀ (p east : Bool),
    ∀ e ∈ segTable 0 p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p east e he
  have h := slab_of_cells (segTable_cells0 p east) (Tile.Construction.Passes.Fup.Cells.seg_slab
      east) e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

/-- Segment cells: `-1 ≤ x ≤ 32`. -/
theorem segTable_x : ∀ (j : Fin 9) (p east : Bool),
    ∀ e ∈ segTable j p east, -1 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p east
  rw [segTable_shift j p east]
  exact forall_shiftEntries (P := fun c => -1 ≤ c.1 ∧ c.1 ≤ 32) (segTable_x_one p east)

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.PassTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PassTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem prefix_x_one : ∀ (p : Bool),
    ∀ e ∈ prefixTable 0 p ++ [prefixExit 0 p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro p e he
  rcases List.mem_append.mp he with he | he
  · have h := slab_of_cells (prefixTable_cells0 p) Tile.Construction.Passes.Fup.Cells.TR_slab e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  · rw [List.mem_singleton.mp he]
    show (31 : ℤ) ≤ 31 ∧ (31 : ℤ) ≤ 32
    exact ⟨by omega, by omega⟩

theorem prefix_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ prefixTable j p ++ [prefixExit j p], 31 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro j p e he
  rcases List.mem_append.mp he with h | h
  · rw [prefixTable_shift j p] at h
    obtain ⟨e₀, he₀, rfl⟩ := mem_shiftEntries h
    exact prefix_x_one p e₀ (List.mem_append_left _ he₀)
  · rw [List.mem_singleton] at h
    subst h
    exact prefix_x_one p (prefixExit 0 p) (List.mem_append_right _ (List.mem_singleton_self _))

theorem head_x_one : ∀ (p : Bool),
    ∀ e ∈ headTable 0 p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro p e he
  have h := slab_of_cells (headTable_cells0 p) Tile.Construction.Passes.Fup.Cells.HR_slab e he
  simp only [Tile.Geometry.Segments.InReg] at h
  omega

theorem head_x : ∀ (j : Fin 9) (p : Bool),
    ∀ e ∈ headTable j p, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 1 := by
  intro j p
  rw [headTable_shift j p]
  exact forall_shiftEntries (P := fun c => -3 ≤ c.1 ∧ c.1 ≤ 1) (head_x_one p)

theorem stationTable_cells (j : Fin 9) (p b : Bool) :
    (stationTable j p b).map Entry.cell = (stationTable 0 p b).map Entry.cell := by
  rw [stationTable_shift j p b, cells_shiftEntries]

theorem prefixTable_cells (j : Fin 9) (p : Bool) :
    (prefixTable j p).map Entry.cell = (prefixTable 0 p).map Entry.cell := by
  rw [prefixTable_shift j p, cells_shiftEntries]

theorem segTable_cells (j : Fin 9) (p east : Bool) :
    (segTable j p east).map Entry.cell = (segTable 0 p east).map Entry.cell := by
  rw [segTable_shift j p east, cells_shiftEntries]

theorem headTable_cells (j : Fin 9) (p : Bool) :
    (headTable j p).map Entry.cell = (headTable 0 p).map Entry.cell := by
  rw [headTable_shift j p, cells_shiftEntries]

end Tile.Construction.Passes.Fup.PassTables



end

-- source: Tile.Construction.Passes.Fup.SeamTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.SeamTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.PassTables

theorem pieceOf_x (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro e he
  cases a with
  | st0 => have := stationTable_extent j p false e he; omega
  | st1 => have := stationTable_extent j p true e he; omega
  | pre => have := prefix_x j p e (List.mem_append_left _ he); omega
  | segW => have := segTable_x j p false e he; omega
  | segE => have := segTable_x j p true e he; omega
  | head => have := head_x j p e he; omega

end Tile.Construction.Passes.Fup.SeamTables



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

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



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

theorem y0 : ∀ a ∈ G0, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

theorem y1 : ∀ a ∈ G1, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

theorem y2 : ∀ a ∈ G2, 2 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by decide

/-- **The return's `y`-band**: every cell (head included) lies in rows `2 … 25` of its leg. -/
theorem ret_y (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m], 2 ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  intro c hc
  rcases cell_cases m c hc with ⟨a, ha, rfl⟩ | ⟨k, -, -, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := y0 a ha; simpa [sh] using this
  · have := y1 a ha; simpa [sh] using this
  · have := y2 a ha; simpa [sh] using this

end Tile.Construction.Return.RetSep



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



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

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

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

-- source: Tile.Construction.Passes.Fan.SegmentSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentSeparation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem polyline_x_bounds (xs : List Pt) (lo hi : Int)
    (hcorner : ∀ q ∈ xs, lo ≤ q.1 ∧ q.1 ≤ hi) :
    ∀ q ∈ polyline xs, lo ≤ q.1 ∧ q.1 ≤ hi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      simpa [polyline] using hcorner q (by simpa [polyline] using hq)
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hcorner q (by simp)
      · have ha := hcorner a (by simp)
        have hb := hcorner b (by simp)
        have hx := axisSegment_x_between a b q hs
        omega
      · exact ih (fun r hr => hcorner r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem lowerPoints_x_bounds (first : Bool) (x : Int)
    (q : Pt) (hq : q ∈ lowerPoints first x) :
    x-1 ≤ q.1 ∧ q.1 ≤ x + (if first then 1 else 0) := by
  have hc : ∀ r ∈ lowerCorners first x,
      x-1 ≤ r.1 ∧ r.1 ≤ x + (if first then 1 else 0) := by
    cases first <;> simp [lowerCorners] <;> omega
  exact polyline_x_bounds (lowerCorners first x)
    (x-1) (x + (if first then 1 else 0)) hc q hq

theorem lowerPiece_x_bounds (p : Parity) (first : Bool) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ lowerPiece p first x) :
    x-1 ≤ a.1 0 ∧ a.1 0 ≤ x + (if first then 1 else 0) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hq := lowerPoints_x_bounds first x (point (lowerPoints first x) i)
    (List.getElem_mem i.isLt)
  simpa [serialPiece,pos] using hq

theorem westPiece_x_bounds (p : Parity) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ westRoutePiece p x) :
    x-31 ≤ a.1 0 ∧ a.1 0 ≤ x-2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hii : i.val < 30 := i.isLt
  simp [pos]
  omega

theorem segment_x_bounds (p : Parity) (first : Bool) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p first j) :
    routeColumn j-32 ≤ a.1 0 ∧
      a.1 0 ≤ routeColumn j + (if first then 1 else 0) := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · have h := lowerPiece_x_bounds p first (routeColumn j) a hlower
      omega
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      omega
  · simp only [List.mem_singleton] at hfork
    subst a
    cases first <;> simp [pos] <;> omega

end Tile.Construction.Passes.Fan.SegmentSeparation



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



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

-- source: Tile.Construction.Align.ApBox
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Align.ApBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Align.PaceJ

open Tile.Construction.Align.PaceJ.BFTableJ (phaseWord)

open Tile.Construction.Align.Chain

open Tile.Construction.Passes.Out.BtermLiftJ (P sh headCell cellsM bodyM routeM_eq routeM_fst)

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

/-- The return cells at shift `sh (m+1)`: `x ∈ [-60, 29]`, `z ∈ [-60, 60]`. -/
theorem xz0 : ∀ c ∈ Tile.Construction.Return.RetSep.G0, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- The middle segment's cells. -/
theorem xz1 : ∀ c ∈ Tile.Construction.Return.RetSep.G1, -60 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- The head path and LU. -/
theorem xz2 : ∀ c ∈ Tile.Construction.Return.RetSep.G2, -59 ≤ c.1 ∧ c.1 ≤ 29 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤
    60 := by decide

/-- **The return's `x`/`z` box**: every cell of the keyed return over `m + 1` stations (head
included) has `x ∈ [-60, 32 m + 60]` and `z ∈ [-60, 60]` in its leg frame. -/
theorem ret_xz (m : ℕ) : ∀ c ∈ cellsM m ++ [headCell m],
    -60 ≤ c.1 ∧ c.1 ≤ 32 * (m : ℤ) + 60 ∧ -60 ≤ c.2.2 ∧ c.2.2 ≤ 60 := by
  intro c hc
  rcases Tile.Construction.Return.RetSep.cell_cases m c hc with
      ⟨a, ha, rfl⟩ | ⟨k, hk1, hk2, a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := xz0 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega
  · have := xz1 a ha
    have hk : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    omega
  · have := xz2 a ha
    obtain ⟨a1, a2, a3⟩ := a
    simp only [sh, Prod.mk_add_mk] at this ⊢
    push_cast; omega

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
  {D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode} {b : Macro}

variable {V : Set (Position 3)} {side : Fin 4} {p₀ : Bool}

end Tile.Construction.Align.ApBox



end

-- source: Tile.Construction.Intake.DispEnvTail
section

set_option autoImplicit false

set_option linter.unusedVariables false

namespace Tile.Construction.Intake.DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fan.StructuralGuide (axisSegment polyline)

section Literal

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.PassTables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.SeamTables

/-- **FUP piece cells: `y ∈ [-1, 25]`, `z ∈ [-1, 18]`** (all passes, parities, kinds). -/
theorem fup_yz (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧
      e.cell.2.2 ≤ 18 := by
  have hyz : ∀ {T : List Tile.Construction.Passes.Fup.PieceGenerated.Entry}
      {L : List Tile.Construction.Passes.Lift.Lift1J.Pt} {x0 x1 : ℤ},
      T.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell = L →
      (∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 (-1) 25 (-1) 18 q) →
      ∀ e ∈ T, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧ e.cell.2.2 ≤ 18 := by
    intro T L x0 x1 hT hL e he
    have h := slab_of_cells hT hL e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  cases a
  · exact hyz ((stationTable_cells j p false).trans (stationTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ false false)
  · exact hyz ((stationTable_cells j p true).trans (stationTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ true true)
  · exact hyz ((prefixTable_cells j p).trans (prefixTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.TR_slab
  · exact hyz ((segTable_cells j p false).trans (segTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.seg_slab false)
  · exact hyz ((segTable_cells j p true).trans (segTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.seg_slab true)
  · exact hyz ((headTable_cells j p).trans (headTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.HR_slab

section FanPos

open Tile.Checker.TreeStock (pos)

/-- The position of every element of a mapped list. -/
theorem map_fst_map {α β : Type} (l : List α) (f : α → Position 3 × β) :
    (l.map f).map Prod.fst = l.map (fun a => (f a).1) := by
  rw [List.map_map]
  rfl

/-- Positions of a `flatMap` whose blocks' positions depend only on the position. -/
theorem map_fst_flatMap {α β : Type} (g : Position 3 × α → List (Position 3 × β))
    (h : Position 3 → List (Position 3)) (hg : ∀ x, (g x).map Prod.fst = h x.1) :
    ∀ l : List (Position 3 × α), (l.flatMap g).map Prod.fst = (l.map Prod.fst).flatMap h
  | [] => rfl
  | x :: l => by
      simp only [List.flatMap_cons, List.map_append, List.map_cons, hg x,
        map_fst_flatMap g h hg l]

/-- Positions of a `flatMap` over any list. -/
theorem map_flatMap_any {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap_any f g l]

theorem all_map_any {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).all q = l.all (fun a => q (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.all_cons, all_map_any f q l]

theorem reader_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralReader.readerPiece p s b).map Prod.fst =
        readerPosL b := by
  unfold Tile.Construction.Passes.Fan.StructuralReader.readerPiece readerPosL
  rw [map_fst_map]

theorem rawStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst =
      rawStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece rawStorePos
  cases p
  · simp only [List.map_append, map_fst_map]
    rfl
  · simp only [List.map_append, map_fst_map]
    rfl

theorem nativeStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst =
      nativeStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece nativeStorePos
  dsimp only
  rw [map_fst_flatMap _ _ ?_, rawStore_fst]
  rintro ⟨q, t⟩
  dsimp only
  split_ifs <;> rfl

theorem excursion_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b).map Prod.fst =
      excursionPos (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece excursionPos
  rw [map_fst_map]

theorem nativeReturn_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPos p (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeReturnPiece
      Tile.Construction.Passes.Fan.Station.nativeReturnPath
    nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    -- `split_ifs` also splits the bridge's `if p then 5 else 3` on the right only (the left
    -- keeps it inside `returnBridge`), so fix `p` and close the inconsistent branches.
    split_ifs <;> cases p <;> first | rfl | contradiction | simp_all
  · cases p <;> rfl

theorem guide_fst (p : Bool) (next : Tile.Construction.Passes.Fan.Core.State) :
    (Tile.Construction.Passes.Fan.StructuralGuide.guidePiece p next).map Prod.fst = guidePos := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.guidePiece guidePos
  rw [map_fst_map]

/-- **The station template's positions are `stationPos`**, for every control state. -/
theorem station_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst =
      stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece stationPos
  simp only [List.map_append, reader_fst, nativeStore_fst, excursion_fst, nativeReturn_fst,
    guide_fst, List.map_cons, List.map_nil]
  all_goals rfl

theorem ofPos_pos (a b c : ℤ) : ofPos (pos a b c) = (a, b, c) := rfl

theorem rawStorePos_eq (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    rawStorePos p b o = startP p b ++ runP p b o.1 ++ termP p o.1 := by
  cases p <;> rfl

theorem cover_rawStore (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((rawStorePos p b o).map ofPos) (rawStoreB p b o.1) := by
  rw [rawStorePos_eq, List.map_append, List.map_append]
  refine ((Shear.covers_points _).append ?_).append (Shear.covers_points _)
  unfold runP
  simp only [List.map_map, Function.comp_def, ofPos_pos]
  exact Shear.covers_upF (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
    (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)

theorem nativeStore_cells (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeStorePos p b o).map ofPos =
      (rawStorePos p b o).flatMap fun q =>
        preS p o.1 q ++ Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (ofPos q) :: [] := by
  unfold nativeStorePos
  try dsimp only
  rw [map_flatMap_any]
  congr 1
  funext q
  try dsimp only
  unfold preS
  split_ifs <;> first | rfl | contradiction

theorem cover_store (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeStorePos p b o).map ofPos)
      ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
          (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
              Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) := by
  rw [nativeStore_cells]
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1) ofPos
      (preS p o.1) (fun _ => [])
    _ (cover_rawStore p b o) ?_
  intro q _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
  · simp at hd

/-- The excursion lies in the segment boxes of its corners. -/
theorem cover_excursion (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((excursionPos o).map ofPos)
      (Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
          o)) := by
  intro q hq
  unfold excursionPos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h :
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i ∈
          Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o := by
    unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint
    exact List.getElem_mem ..
  obtain ⟨bx, hbx, hin⟩ :=
    Tile.Construction.Passes.Lift.PolylineShear.covers_polyline
        (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) _ h
  exact ⟨bx, hbx, hin⟩

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    polyline guideCorners := rfl

/-- The guide lies in the segment boxes of its corners. -/
theorem cover_guide : Segments.Covers (guidePos.map ofPos) (Segments.pieceBoxes guideCorners) := by
  intro q hq
  unfold guidePos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
      Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
    unfold Tile.Construction.Passes.Fan.StructuralGuide.thisPoint
        Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
    exact List.getElem_mem ..
  rw [guidePoints_eq] at h
  obtain ⟨bx, hbx, hin⟩ := Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners
      _ h
  exact ⟨bx, hbx, hin⟩

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w =
      ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0), (3, 17, 0),
          (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w =
      ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
          (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints
  simp only [Shear.map_bind_cast]

theorem cover_return (p w : Bool) :
    Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
        (rawReturnB p w) := by
  cases p
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w) _
    rw [even_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 3 17 3 17)).append
      (Shear.covers_points _)
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w) _
    rw [odd_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 5 18 3 18)).append
      (Shear.covers_points _)

theorem finRange_returnPoint (p w : Bool) :
    (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).map
      (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w) =
          Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w := by
  first
    | exact List.finRange_map_get (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [Tile.Construction.Passes.Fan.StructuralReturn.returnPoint])

theorem nativeReturn_cells (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeReturnPos p o).map ofPos =
      (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
          o.1).length).flatMap (fun i =>
        ([] : List (ℤ × ℤ × ℤ)) ++
          Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1 i) :: postR p o.1 i) ++
                loC p := by
  unfold nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    try dsimp only
    unfold postR
    cases Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i <;> rfl
  · cases p <;> rfl

theorem cover_nativeReturn (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeReturnPos p o).map ofPos)
      (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
          (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1,
              3))]) ++ pts (loC p)) := by
  rw [nativeReturn_cells]
  refine Segments.Covers.append ?_ (Shear.covers_points _)
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
    (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1) (fun _ => []) (postR p o.1) _
        ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p o.1
  · intro i _ d hd
    simp only [List.nil_append, postR] at hd
    -- case on the crossing only: `split_ifs` would also split the bridge column `if p`
    by_cases hc : Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i = true
    · rw [if_pos hc, List.mem_singleton] at hd
      rw [hd]
      exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
    · rw [if_neg hc] at hd
      simp at hd

/-- **The station cells lie in the station boxes.** -/
theorem cover_station (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((stationPos p b o).map ofPos) (stBoxes p b o) := by
  unfold stationPos stBoxes
  simp only [List.map_append]
  exact (((((Shear.covers_points _).append (cover_store p b o)).append (cover_excursion o)).append
    (cover_nativeReturn p o)).append cover_guide).append (Shear.covers_points _)

theorem posOK_of_box {bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} {x : Position 3} (h : fanBox bx = true)
    (hc : Segments.InBox bx.1 bx.2 (ofPos x)) : posOK x = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  unfold Segments.InBox at hc
  simp only [ofPos] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  unfold posOK
  refine decide_eq_true ⟨⟨by omega, by omega, by omega, by omega⟩, fun hx hz => ?_⟩
  rcases h5 (by omega) (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; omega
  · right; omega

/-- Every box of a concatenation. -/
theorem ball_append {L M : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))}
    (hL : ∀ bx ∈ L, fanBox bx = true) (hM : ∀ bx ∈ M, fanBox bx = true) :
    ∀ bx ∈ L ++ M, fanBox bx = true :=
  fun bx hbx => (List.mem_append.mp hbx).elim (hL bx) (hM bx)

theorem reader_boxes (b : Bool) : ∀ bx ∈ pts ((readerPosL b).map ofPos), fanBox bx = true := by
  cases b <;> decide +kernel

theorem store_boxes (p b w : Bool) :
    ∀ bx ∈
        (rawStoreB p b w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2))],
      fanBox bx = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem excursion_boxes (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
        o), fanBox bx = true := by
  obtain ⟨a, c, d⟩ := o
  cases a <;> cases c <;> cases d <;> decide +kernel

theorem return_boxes (p w : Bool) :
    ∀ bx ∈
        ((rawReturnB p w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3))]) ++
            pts (loC p),
      fanBox bx = true := by
  cases p <;> cases w <;> decide +kernel

theorem guide_boxes : ∀ bx ∈ Segments.pieceBoxes guideCorners, fanBox bx = true := by
  decide +kernel

theorem fork_boxes : ∀ bx ∈ pts ([pos 31 1 0].map ofPos), fanBox bx = true := by
  decide +kernel

theorem stBoxes_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ stBoxes p b o, fanBox bx = true := by
  unfold stBoxes
  exact ball_append (ball_append (ball_append (ball_append (ball_append (reader_boxes b)
    (store_boxes p b o.1)) (excursion_boxes o)) (return_boxes p o.1)) guide_boxes) fork_boxes

/-- **Every FAN station shape satisfies the station check**, for every parity, read bit and
output, read off the boxes. -/
theorem stationPos_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (stationPos p b o).all posOK = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨bx, hbx, hin⟩ := cover_station p b o (ofPos x) (List.mem_map_of_mem hx)
  exact posOK_of_box (stBoxes_ok p b o bx hbx) hin

theorem stationOK_all : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    stationOK p s b = true := by
  intro p s b
  have h : (stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).all posOK =
      true :=
    stationPos_ok p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)
  rw [← station_fst, all_map_any] at h
  exact h

end FanPos

open Tile.Construction.Passes.Fan.Driver in
/-- **FAN station templates**: `y ∈ [-1, 22]`, `z ∈ [-44, 7]`, and the station fact on the low
`x` face: `x = -1 ∧ z ≤ 0 → y ∈ {-1, 3}`. -/
theorem station_box (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ∀ q ∈ (fanDriver p).template s b,
      (-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3) := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (stationOK_all p s b) q hq)

/-- **The head**: `x ∈ [-3, 1]`, `y ∈ [8, 25]`, `z ∈ [-43, 11]`, and no head cell is a gate. -/
theorem head_box : ∀ j, j < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length →
    (-3 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ≤ 1 ∧
      8 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ≤ 25 ∧
      -43 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ≤ 11) ∧
    ∀ k : Fin 3, Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j ≠
      Tile.Checker.TreeStock.pos (-1) 18 (-(21 * (k.val : ℤ))) := by
  decide +kernel

end Literal

/-- Axis interpolation keeps the third coordinate between its endpoints. -/
theorem axisSegment_z_between (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ axisSegment a b) : min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2 := by
  by_cases hx0 : b.1 - a.1 = 0
  · by_cases hy0 : b.2.1 - a.2.1 = 0
    · by_cases hp : 0 < b.2.2 - a.2.2
      · have hlt : a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
            (a.1, a.2.1, a.2.2 + ((i + 1 : Nat) : Int))) := by
          simpa [axisSegment, hx0, hy0, hp, hlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn : i < (b.2.2 - a.2.2).natAbs := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
        simp only
        omega
      · have hz0 : b.2.2 - a.2.2 ≤ 0 := by omega
        have hnlt : ¬ a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun (i : Nat) =>
            (a.1, a.2.1, a.2.2 + (-1 + -(i : Int)))) := by
          simpa [axisSegment, hx0, hy0, hp, hnlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by ring, Int.natAbs_neg,
          Int.natAbs_of_nonneg (by omega)] at hn'
        simp only
        omega
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
      simpa [axisSegment, hx0] using hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **A polyline stays in every `y`/`z` box containing its corners.** -/
theorem polyline_yz_bounds (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (ylo yhi zlo zhi : Int) :
    (∀ q ∈ xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi) →
    ∀ q ∈ polyline xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hs
        have hz := axisSegment_z_between a b q hs
        have hyl := le_min ha.1 hb.1
        have hyu := max_le ha.2.1 hb.2.1
        have hzl := le_min ha.2.2.1 hb.2.2.1
        have hzu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

section Bases

end Bases

end Tile.Construction.Intake.DispEnvTail



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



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

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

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

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

end Tile.Construction.Select.Cube



end

end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The record count of an anchored root is below its word length. -/
theorem content_n_le {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.content.n ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  have hl := anchored_length h
  rw [root.word_eq, List.length_cons] at hl
  have := six_n_le_render root.content
    (Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val root.content.n 0)
  omega

/-- The scale facts used by every piece: `32 L + 501 ≤ 17 h`. -/
theorem scale_bound (n : ℕ) :
    32 * ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 565 ≤ 17 *
        (Tile.Construction.Model.Scale.heightR5 n : ℤ) := by
  obtain ⟨-, hsc, -, -⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz at hsc
  rw [← hC2] at hsc
  push_cast at hsc
  omega

theorem mem_elbowSlots : ∀ (l : List Tile.Construction.Select.Select.Slot)
    (x : Tile.Construction.Select.Select.Slot),
    x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots l → ∃ y ∈ l, x.1 = y.1 ∨ x.1 = y.1 +
        Tile.Construction.Select.Select.pos 0 0 1
  | a :: b :: c :: rest, x, hx => by
    unfold Tile.Construction.Passes.Cbp.Elbow.elbowSlots at hx
    split_ifs at hx with h
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨a, by simp, Or.inl rfl⟩
      · exact ⟨a, by simp, Or.inr rfl⟩
      · exact ⟨c, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp [hx], Or.inl rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨y, hy, he⟩ := mem_elbowSlots (b :: c :: rest) x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
  | [], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_], x, hx => ⟨x, hx, Or.inl rfl⟩
  | [_, _], x, hx => ⟨x, hx, Or.inl rfl⟩

/-- Every slot of an installed CBP row (either parity) lies in `[-1,31]×[-1,20]×[0,8]`. -/
theorem cbp_slot_box (side : Fin 4) (odd b bp : Bool) {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 8 := by
  cases odd
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Tile.Construction.Select.Cube.even_slot_box side false rfl b
      bp hx
    exact ⟨h0, h1, h2, h3, h4, by omega⟩
  · have hx' : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp) := hx
    obtain ⟨y, hy, he⟩ := mem_elbowSlots _ x hx'
    have hD : Tile.Construction.Family.Select.oddData side ∈
        Tile.Construction.Chain.LiftOutBox.bfData := by
      fin_cases side <;> simp [Tile.Construction.Family.Select.oddData,
          Tile.Construction.Chain.LiftOutBox.bfData]
    have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
    simp only [Bool.and_eq_true] at hB
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hy
    rcases he with he | he
    · rw [he]; exact ⟨y0, y1, y2, y3, y4, by omega⟩
    · rw [he]
      simp only [Pi.add_apply, Tile.Construction.Select.Select.pos, Matrix.cons_val_zero,
          Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

theorem phaseWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (k : ℕ) :
    (root.phaseWord k).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord k).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fupWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9) :
    (root.fupWord pass).bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem fanWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.fanWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

/-- The station origin of a westward-pitch driver is `32 c` east of the first station. -/
theorem stationOrigin_coords {Lb : Type} [DecidableEq Lb]
    (D : Tile.Construction.Passes.Driver.Driver 3 Lb) (h0 : D.shift 0 = -32)
    (h1 : D.shift 1 = 0) (h2 : D.shift 2 = 0) (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 0 = 32 * (c : ℤ) ∧
      Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 1 = 0 ∧
        Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len c 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, len = c + 1 + k := ⟨len - c - 1, by omega⟩
  have e1 : c + 1 + k - 1 = c + k := by omega
  have e2 : c + k - c = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply] <;>
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp only [h0, h1, h2] <;> push_cast <;> ring

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

/-- Every FUP table entry has `x ∈ [-3,32]`, `y ∈ [-1,25]`, `z ∈ [-1,18]`. -/
theorem fup_entry_box (j : Fin 9) (p : Bool) (a : Tile.Construction.Passes.Fup.SeamTables.PieceId)
    {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
        (he : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf j p a) :
    -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18 := by
  obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fup.SeamTables.pieceOf_x j p a e he
  obtain ⟨y0, y1, z0, z1⟩ := Tile.Construction.Intake.DispEnvTail.fup_yz j p a e he
  exact ⟨x0, x1, y0, y1, z0, z1⟩

/-- A FUP frame point is the root frame at the FUP base plus the pass offset. -/
theorem fupFrame_place (root : Root) (pass : Fin 9) (u : Position 3) :
    (root.fupFrame pass).place u = root.frame.place
      (Tile.Checker.TreeStock.pos 0 (17 * ((root.content.n + 2 : ℕ) : ℤ)) 0 +
        (Tile.Construction.Passes.Fup.Stage.ofsAt 0 pass.val + u)) := by
  unfold Root.fupFrame Root.fupFirstFrame
  rw [shift_place, shift_place]

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

/-- Segment cells, either kind (`first` or not): `y ∈ [8,19]`, `z ∈ [-44,9]`. -/
theorem segment_yz_any (p first : Bool) (j : ℕ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label)
    (ha : a ∈ segmentPiece p first j) :
    8 ≤ a.1 1 ∧ a.1 1 ≤ 19 ∧ -44 ≤ a.1 2 ∧ a.1 2 ≤ 9 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hlower
      have hc : ∀ r ∈ lowerCorners first (routeColumn j),
          8 ≤ r.2.1 ∧ r.2.1 ≤ 19 ∧ -44 ≤ r.2.2 ∧ r.2.2 ≤ 9 := by
        cases first <;> simp [lowerCorners]
      have hq := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 8 19 (-44) 9 hc
        (point (lowerPoints first (routeColumn j)) i) (List.getElem_mem i.isLt)
      simpa [serialPiece, Tile.Checker.TreeStock.pos] using hq
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hwest
      simp [Tile.Checker.TreeStock.pos]
  · simp only [List.mem_singleton] at hfork
    subst a
    simp [Tile.Checker.TreeStock.pos]

/-- Tail cells at column `x`: `x ∈ [x, x+1]`, `y ∈ [2,8]`, `z ∈ [0,5]`. -/
theorem tail_box (p : Bool) (x : ℤ)
    (a : PhysicalMove 3 Tile.Construction.Passes.Fan.Core.Label) (ha : a ∈ tailPiece p x) :
    x ≤ a.1 0 ∧ a.1 0 ≤ x + 1 ∧ 2 ≤ a.1 1 ∧ a.1 1 ≤ 8 ∧ 0 ≤ a.1 2 ∧ a.1 2 ≤ 5 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  have hmem : point (tailPoints x) i ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
      [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] :=
    List.dropLast_subset _ (List.getElem_mem i.isLt)
  have hxy := Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds _ x (x+1) 2 8
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  have hyz := Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds _ 2 8 0 5
    (by intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _ hmem
  simp only [serialPiece, Tile.Checker.TreeStock.pos]
  simp
  omega

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Select.Clearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Clearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

-- source: Tile.Construction.Intake.DeliveryPrefixDeep
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Intake.DeliveryPrefixDeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Dispatch.Cube

open Tile.Construction.Seed.Interior (Deep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of chain row `9`--`17h+94` and the lane's horizontal range is at depth
at least `123` from every face (`Tile.Construction.Chain.RegionOwned.deep_depth` without the height
bound). -/
theorem lane_depth (n : ℕ) {C : ℕ} (hC : (C : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n)
    {q : Position 3}
    (h0 : -100 ≤ q 0 ∧ q 0 ≤ 32 * (C : ℤ) + 119)
    (h1 : 9 ≤ q 1 ∧ q 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 94) (s f : Fin 4) :
    123 ≤ Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n)
        f (Tile.Construction.Intake.Lane.lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x0, x1⟩ := h0
  obtain ⟨y0, y1⟩ := h1
  rw [hH]
  unfold Tile.Construction.Intake.Lane.lanePt
  fin_cases s <;> fin_cases f <;>
    simp only [Tile.Construction.Native.RetentionNotch.depthOf,
        Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY] <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch box at row `≥ -8` is deep.** -/
theorem select_point_deep (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -8 ≤ u 1 ∧ u 1 ≤ 17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ))
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Deep code.tiles.length ((context.selectFrame hcode hseed).place u) := by
  have hc := Tile.Construction.Select.Cube.select_point_cube (hcode := hcode) (hseed := hseed)
      context u h0
    ⟨by omega, by omega⟩ h2
  rw [Tile.Construction.Select.Clearance.selectFrame_lane] at hc ⊢
  intro f
  rw [hc]
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1,
      Tile.Construction.Model.ServiceModel.centred_at]
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hd := lane_depth code.tiles.length (C := Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length) hCL
    (q := Position.translate ![0, 17, 0] u)
    ⟨by simp only [Position.translate_apply, Matrix.cons_val_zero]; omega,
      by simp only [Position.translate_apply, Matrix.cons_val_zero]; omega⟩
    ⟨by simp only [Position.translate_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega,
      by simp only [Position.translate_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
         unfold Tile.Construction.Chain.RetentionHome.hz; omega⟩
    (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver context.side).2 f
  omega

/-- The same box in an anchored root's frame (the receiver's SELECT frame). -/
theorem root_point_deep {root : Root} (h : AnchoredRoot code hcode hseed root) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -8 ≤ u 1 ∧ u 1 ≤ 17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ))
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Deep code.tiles.length (root.frame.place u) := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  rw [hframe, hf]
  exact select_point_deep context u h0 h1 h2

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

theorem cbpStation_deep (c : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpStation root phase c trace).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ c.isLt]
  apply root_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_deep
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hc : exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq exit.column.isLt (phaseWord_length h phase.val)
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
    List.mem_singleton] at hm
  subst hm
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt]
  apply root_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpReturn_deep
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hlen := phaseWord_length h phase.val
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves]
      at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
      ((root.phaseWord phase.val).bits.length - 1)).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_map_of_mem (List.mem_append_left _ hmv)
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
  obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
  have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM
      ((root.phaseWord phase.val).bits.length - 1) ++
      [Tile.Construction.Passes.Out.BtermLiftJ.headCell ((root.phaseWord phase.val).bits.length -
          1)] :=
    List.mem_append_left _ hc
  obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
  obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
  have hm1 : (((root.phaseWord phase.val).bits.length - 1 : ℕ) : ℤ) =
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
    rw [hlen]; push_cast; ring
  rw [hm1] at cx1
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place]
  dsimp only
  rw [← hpc]
  obtain ⟨a, b, z⟩ := c
  apply root_point_deep h <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos]
        at cx0 cx1 cy0 cy1 cz0 cz1 ⊢ <;> omega

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

/-- The common FUP finish: an entry `e` at an offset `o` of the FUP pass frame. -/
theorem fup_point_deep (o : Position 3) {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    Deep code.tiles.length
        ((root.fupFrame pass).place
          (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry
              e).1)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hn := content_n_le h
  have hp := pass.isLt
  have hsc := scale_bound code.tiles.length
  rw [fupFrame_place]
  apply root_point_deep h <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_deep (c : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupStation root pass c).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[c.val]'c.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[c.val]'c.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ c.isLt
  exact fup_point_deep h pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_deep {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_deep (segment : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  have hs := segment.isLt
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if decide (segment.val = 0) then .segE else .segW) := by
    cases hb : decide (segment.val = 0) <;> rw [hb] at he <;> exact he
  set k := (root.fupWord pass).bits.length - 1 - segment.val with hkv
  have hk : (k : ℤ) + segment.val + 1 = (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 2 := by
    have : k + segment.val + 1 = (root.fupWord pass).bits.length := by omega
    exact_mod_cast this.trans hlen
  have hor : ∀ i, (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
      k i =
      (k : ℤ) * (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).shift
          i :=
    fun i => Tile.Construction.Passes.Driver.Driver.origin_apply _ _ i
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_deep {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

end FUP

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

/-- The common FAN finish: a local point `q` of the FAN frame. -/
theorem fan_point_deep (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    Deep code.tiles.length
        (root.fanFrame.place q) := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  have hn := content_n_le h
  have hsc := scale_bound code.tiles.length
  rw [fanFrame_place]
  apply root_point_deep h <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fanStation_deep (c : Fin root.fanWord.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanStation root c).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ c.isLt
  apply fan_point_deep h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_deep (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_deep h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_deep h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_deep h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_deep (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_deep h <;> omega

theorem fanGate_deep (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

end FAN

theorem placed_deep (f : NativeFrame) (ms : List StringMove)
    (hc : ∀ m ∈ ms, Deep code.tiles.length (f.place m.1)) :
    ∀ m ∈ placed f ms, Deep code.tiles.length m.1 := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hc a ha

theorem pieceMoves_deep (P : SourcePiece) (ha : AnchoredRoot code hcode hseed P.root) :
    ∀ m ∈ pieceMoves P, Deep code.tiles.length m.1 := by
  apply placed_deep
  intro m hm
  cases P with
  | cbpStation root phase c trace => exact cbpStation_deep ha phase c trace hm
  | cbpExtra root phase exit key => exact cbpExtra_deep ha phase exit key hm
  | cbpReturn root phase exit key => exact cbpReturn_deep ha phase exit key hm
  | fupStation root pass c => exact fupStation_deep ha pass c hm
  | fupPrefix root pass => exact fupPrefix_deep ha pass hm
  | fupSegment root pass segment => exact fupSegment_deep ha pass segment hm
  | fupHead root pass => exact fupHead_deep ha pass hm
  | fanStation root c => exact fanStation_deep ha c hm
  | fanReset root live => exact fanReset_deep ha live hm
  | fanHead root live => exact fanHead_deep ha live hm
  | fanGate root live bay => exact fanGate_deep ha live bay hm

theorem phaseMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (phase : Fin (root.content.n+1)) :
    ∀ m ∈ phaseMoves root phase, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_deep _ ha m hm
    · exact pieceMoves_deep _ ha m hm
  · exact pieceMoves_deep _ ha m hm

theorem fupMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (pass : Fin 9) : ∀ m ∈ fupMoves root pass, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_deep _ ha m hm
      · exact pieceMoves_deep _ ha m hm
    · obtain ⟨segment,hs,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_deep _ ha m hm
  · exact pieceMoves_deep _ ha m hm

theorem fanMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (bay : Fin 3) : ∀ m ∈ fanMoves root bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_deep _ ha m hm
      · exact pieceMoves_deep _ ha m hm
    · exact pieceMoves_deep _ ha m (List.mem_of_mem_take hm)
  · exact pieceMoves_deep _ ha m hm

/-- **Every dispatch trunk move of an anchored root is deep.** -/
theorem trunkMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root) (bay : Fin 3) :
    ∀ m ∈ trunkMoves root bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase,hp,hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_deep root ha phase m hm
    · obtain ⟨pass,hp,hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_deep root ha pass m hm
  · exact fanMoves_deep root ha bay m hm

section Select

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- A whole even SELECT station row of the selected word is deep. -/
theorem stationRaw_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (column : Fin sel.role.word.bits.length) (row : Tile.Construction.Select.Select.Row) :
    ∀ m ∈ stationRaw sel.role.side sel.role.odd sel.role.word.bits.length column.val row,
      Deep code.tiles.length (sel.role.frame.place m.1) := by
  intro m hm
  have hlen : sel.role.word.bits.length=Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length+2 := by
    rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context
  have hcol : column.val<Tile.Construction.Model.PayloadScale.r5C code.tiles.length+2 :=
      lt_of_lt_of_eq column.isLt hlen
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := Tile.Construction.Select.Cube.even_slot_box _ _ sel.even _ _ hslot
  have hsc := scale_bound code.tiles.length
  rw [sel.frame_eq,Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ column.isLt]
  apply select_point_deep
  · simp only [Position.translate_apply,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_one,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_two,Matrix.tail_cons,
      Matrix.head_cons]; omega

/-- The selected exit's extra and keyed return are deep. -/
theorem return_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (extra : Bool) :
    ∀ m ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves),
      Deep code.tiles.length (sel.role.frame.place m.1) := by
  intro m hm
  have hbits : sel.role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context
  have hsc := scale_bound code.tiles.length
  rw [sel.frame_eq]
  cases extra
  · rw [if_neg Bool.false_ne_true] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves at hm
    obtain ⟨mv, hmv, hmeq⟩ := List.mem_map.mp hm
    have hfst : m.1 = mv.1 := by rw [← hmeq]
    have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
        (sel.role.word.bits.length - 1)).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
      exact List.mem_map_of_mem (List.mem_append_left _ hmv)
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
    obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
    have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM (sel.role.word.bits.length - 1) ++
        [Tile.Construction.Passes.Out.BtermLiftJ.headCell (sel.role.word.bits.length - 1)] :=
            List.mem_append_left _ hc
    obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
    obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
    have hm1 : ((sel.role.word.bits.length - 1 : ℕ) : ℤ) =
        Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
      rw [hbits]; push_cast; ring
    rw [hm1] at cx1
    rw [hfst, ← hpc]
    obtain ⟨a, b, z⟩ := c
    apply select_point_deep
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_zero]
        at cx0 cx1 ⊢; omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_one,
        Matrix.cons_val_zero] at cy0 cy1 ⊢
      omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_two,
        Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at cz0 cz1 ⊢
      omega
  · rw [if_pos rfl] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves at hm
    rw [List.mem_singleton] at hm
    have hcol : sel.exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 :=
      lt_of_lt_of_eq sel.exit.column.isLt hbits
    have hpos : m.1 = ![32 * (sel.exit.column.val : ℤ), 0, 0] +
        Tile.Checker.TreeStock.pos 31 2 0 := by
      rw [hm]
      show Position.translate _ _ = _
      rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ sel.exit.column.isLt]
      rfl
    rw [hpos]
    apply select_point_deep
    · simp [Tile.Checker.TreeStock.pos]; omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega

/-- **Every move of the SELECT continuation is deep.** -/
theorem selectContinuation_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
    x u) :
    ∀ m ∈ selectContinuation sel, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · apply placed_deep _ _ (fun a ha => stationRaw_deep sel sel.role.column sel.role.trace.row a
          (List.mem_of_mem_drop ha)) m hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact placed_deep _ _ (stationRaw_deep sel c
          (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row) m hm
    · exact placed_deep _ _ (return_deep sel true) m hm
  · exact placed_deep _ _ (return_deep sel false) m hm

/-- **The SELECT continuation and the dispatch trunk are deep.** -/
theorem delivery_deep_proof (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hs | ht
  · exact selectContinuation_deep sel m hs
  · exact trunkMoves_deep sel.root sel.anchored bay m ht

end Select

end Tile.Construction.Intake.DeliveryPrefixDeep

open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms select_point_deep

open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms trunkMoves_deep

open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms selectContinuation_deep




end

end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixDeep in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Intake.DeliveryMoves in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece) in
open Tile.Construction.Dispatch.Anchor (AnchoredRoot) in
open Tile.Construction.Seed.Interior (Deep) in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove) in
open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2} {u : TileType 2 (GluePort code.Label)} (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3),
    ∀ m ∈ delivery sel bay, Deep code.tiles.length m.1 :=
  @Tile.Construction.Intake.DeliveryPrefixDeep.delivery_deep_proof
end
