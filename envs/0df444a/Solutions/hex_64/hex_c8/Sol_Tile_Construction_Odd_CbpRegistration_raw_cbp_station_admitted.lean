-- Prove2me | solution 1 for Tile.Construction.Odd.CbpRegistration.raw_cbp_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T00:07:16.27298+00:00
-- url     : https://prove2.me/submissions/9d790672-55f3-4248-916a-d823338505e1

import Theorems.hex_ba.hex_f4.Thm_Tile_Construction_Odd_SlotReceiver_slot_star_fibre
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
import Definitions.hex_26.hex_cb.Def_Tile_Construction_Tower_ChoiceCut
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_bd.hex_68.Thm_Tile_Construction_Orientation_SelectFibre_slot_star_fibre
import Theorems.hex_39.hex_12.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_numeric_route
import Definitions.hex_18.hex_61.Def_Tile_Construction_Dispatch_GuideOccupied
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Init.Core
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.WF
import Lean.Elab.DocString.Builtin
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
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
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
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
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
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
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Choice
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace DeclRun

variable {S : System d Label}

end DeclRun

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem origin_one : D.origin 1 = D.shift := by
  funext i
  simp [origin, Position.translate]

theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
      simp only [origin, Position.translate_apply, ih]
      push_cast
      ring

@[simp] theorem stations_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.stations s (σ :: w) = (s, σ, w) :: D.stations (D.step s σ) w := rfl

theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (p q : Position d)
    (hq : E.lo ≤ q E.axis ∧ q E.axis ≤ E.hi)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q = p) :
    j = 1 ∧ q E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
      Position.translate (D.origin j) q.1.1 ≠ q'.1.1 := by
  intro j hj s σ s' σ' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj q'.1.1 q.1.1 (E.extent s σ q hq)
    (E.extent s' σ' q' hq') heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' σ' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
      ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1 := by
  intro j hj s σ s' σ' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj (D.exit s' σ' true).1 q.1.1 (E.extent s σ q hq)
    (E.exit_extent s' σ' hlive) heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' σ' hlive hlo

end Driver

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

theorem mem_selIndex_lookup (S : System 3 Label) (key : PortKey 3 Label) (v : PTile) :
    v ∈ (selIndex S).lookup key ↔ v ∈ S.tileSet ∧ v key.1 = key.2 := by
  unfold PortIndex.lookup
  split_ifs with hk
  · simp [selIndex]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hv hvk
    apply hk
    simp only [selIndex, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨v, hv, key.1, by rw [hvk]⟩

/-- The receivers through `selIndex` of a labelled face. -/
theorem mem_indexedIncoming (S : System 3 Label) (hS : S.glue = physics) (u : PTile)
    (o : Direction 3) (L : Label) (hu : u o = some L) (v : PTile) :
    v ∈ indexedIncoming S (selIndex S) u o ↔ v ∈ S.tileSet ∧ v o.opposite = some L := by
  unfold indexedIncoming
  rw [hu]
  simp only [hS, physics, Nat.lt_irrefl, zero_lt_one, if_true]
  exact mem_selIndex_lookup S _ v

/-- `selIndex` is exact at every tile. -/
theorem exactAt_selIndex (S : System 3 Label) (hS : S.glue = physics) (u : PTile) :
    ExactAt S (selIndex S) u := by
  intro o
  ext v
  rw [mem_incomingTiles]
  cases hu : u o with
  | none =>
      simp [indexedIncoming, hu, GluePhysics.interactionLaw, GluePhysics.bond]
  | some L =>
      rw [mem_indexedIncoming S hS u o L hu]
      simp only [hS, GluePhysics.interactionLaw, GluePhysics.bond_pos_iff, physics]
      constructor
      · rintro ⟨hv, hvo⟩
        exact ⟨hv, L, hvo, rfl, zero_lt_one⟩
      · rintro ⟨hv, L', h1, h2, -⟩
        cases h2
        exact ⟨hv, h1⟩

namespace Data

variable (D : Data)

/-- **Who can receive a stock-class face.**  A tile of the system carrying a
stock class `c` at `q` (not a launch label at `+z`) is a shape tile at some
row whose slot is a site of `c`, or an extra tile with `q` an extra direction
of `c`. -/
theorem fibre_cases (S : System 3 Label) (hfor : D.Foreign S) (hC : D.Complete)
    (v : PTile) (hv : v ∈ S.tileSet) (q : Direction 3) (c : ℕ) (vals : List ℕ)
    (hq : v q = some (c, vals)) (hc : c < D.nClasses) (hnl : ¬ (q = zp ∧ c = D.launchClass)) :
    (∃ r' ∈ D.rows, ∃ x ∈ D.slots r'.b r'.bp, v = D.tile x.2.1 r' ∧
      ((r'.b, r'.bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c ∧
      ∃ A', x.2.1.face q = some (c, A') ∧ A'.map (evalSel D.keyOf r') = vals) ∨
    (v ∈ D.extras ∧ q ∈ D.extraDirs c) := by
  rcases hfor v hv with hs | hf
  · rcases (D.mem_stock v).1 hs with ⟨r', hr', x, hx, rfl⟩ | he
    · left
      rw [tile_apply] at hq
      cases hface : x.2.1.face q with
      | none => rw [hface] at hq; simp at hq
      | some f =>
          obtain ⟨c', A'⟩ := f
          rw [hface] at hq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, hvals⟩ := hq
          have hcl : x.2.1.classAt q = some c' := by simp [Kind.classAt, hface]
          exact ⟨r', hr', x, hx, rfl, (hC.slots _ _ x hx q c' hcl).2, A', hface, hvals⟩
    · right
      exact ⟨he, (hC.extras v he q (c, vals) hq).2⟩
  · exact absurd (hf q (c, vals) hq hc) hnl

theorem uniqueB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (o : Direction 3) (κ κ' : Kind) (h : D.uniqueB o κ κ' = true)
    (r : Row) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsites⟩, hextra⟩, hclosed⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : x.2.1 = κ' := by simpa using hsites _ hsite
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          exact D.closedB_sound κ' A hclosed r r' hvals
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

theorem uniqueRowB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp : Bool) (o : Direction 3) (κ κ' : Kind)
    (h : D.uniqueRowB b bp o κ κ' = true) (r : Row) (hr : r ∈ D.rows) (hb : r.b = b)
    (hbp : r.bp = bp) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueRowB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsA⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · rcases hsites _ hsite with hz | ⟨⟨hzb0, hzbp0⟩, hk0⟩
          · exact absurd rfl hz
          have hzb : r'.b = b := hzb0
          have hzbp : r'.bp = bp := hzbp0
          have hk : x.2.1 = κ' := hk0
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          have hsv : evalSel D.keyOf r' Sel.s = evalSel D.keyOf r Sel.s :=
            (List.map_inj_left.mp hvals) Sel.s hsA
          have := D.row_eq_of_opts hfun r r' hr hr' hsv (hzb.trans hb.symm)
            (hzbp.trans hbp.symm)
          rw [this]
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

theorem emptyB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (d : Direction 3) (κ : Kind) (h : D.emptyB d κ = true) (r : Row) :
    indexedIncoming S (selIndex S) (D.tile κ r) d = ∅ := by
  unfold emptyB at h
  cases hf : κ.face d with
  | none =>
      have hu : D.tile κ r d = none := by rw [tile_apply, hf]; rfl
      simp [indexedIncoming, hu]
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true ] at h
      obtain ⟨⟨⟨hc, hnl⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r d = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ d _ hu]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hv hvo
      have hnl' : ¬ (d.opposite = zp ∧ c = D.launchClass) := by
        rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
      rcases D.fibre_cases S hfor hC v hv d.opposite c _ hvo hc hnl' with
        ⟨r', -, x, -, -, hsite, -⟩ | ⟨-, hdir⟩
      · have hk := hsites _ hsite
        simp at hk
      · exact hextra hdir

theorem othersB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3)
    (h : D.othersB occ p κ o = true) (r : Row) :
    ∀ e, e ≠ o → nbr p e ∈ occ.toFinset ∨
      indexedIncoming S (selIndex S) (D.tile κ r) e = ∅ := by
  intro e he
  have hh := List.all_eq_true.mp h e (mem_directions e)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with (hh | hh) | hh
  · exact absurd hh he
  · exact Or.inl (List.mem_toFinset.mpr hh)
  · exact Or.inr (D.emptyB_sound S hS hfor hC e κ hh r)

theorem choiceB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (b : Bool) (o : Direction 3) (κ : Kind) (h : D.choiceB b o κ = true)
    (r : Row) (hr : r ∈ D.rows)
    (hmem : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = D.choiceTiles r.s b := by
  unfold choiceB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hc⟩, hnl⟩, hsites⟩, hextra⟩, hf0⟩, hf1⟩ := h
      subst hA
      have hu : D.tile κ r o = some (c, [r.s]) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu]
      simp only [choiceTiles, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : r'.b = b ∧ x.2.1 = D.choiceKind r'.b r'.bp := by
            simpa using hsites _ hsite
          obtain ⟨hb, hkind⟩ := hk
          subst hb
          have hface := hA'
          rw [hkind] at hface
          have hcases : A' = [Sel.s] := by
            cases hbp : r'.bp
            · rw [hbp, hf0] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
            · rw [hbp, hf1] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
          subst hcases
          simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hvals
          have hopt := ((D.mem_rows r').1 hr').2
          refine ⟨(r'.bp, r'.t), ?_, ?_⟩
          · rw [← hvals]; exact hopt
          · rw [hkind]
            obtain ⟨s', b', bp', t'⟩ := r'
            simp only at hvals ⊢
            subst hvals
            rfl
        · exact absurd hdir hextra
      · rintro ⟨o', ho', rfl⟩
        refine ⟨hmem o' ho', ?_⟩
        rw [tile_apply]
        cases hbp : o'.1
        · rw [hf0]; rfl
        · rw [hf1]; rfl

theorem zm_eq_opposite_zp : zp.opposite = zm := rfl

theorem ym_eq_opposite_yp : yp.opposite = ym := rfl

theorem exitLUB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitLUB κ = true) (r : Row)
    (hmem : D.luTile r.t ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) zp = {D.luTile r.t} := by
  unfold exitLUB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hf, hc⟩, hsites⟩, hextra⟩, hlu⟩, hclosed⟩ := h
  have hu : D.tile κ r zp = some (D.launchClass, [r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ zp _ hu, Finset.mem_singleton, zm_eq_opposite_zp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv zm D.launchClass _ hvo hc hnl with
      ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
    · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
      rw [hk] at hA' ⊢
      rw [hlu] at hA'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
      subst hA'
      unfold luTile
      apply D.closedB_sound D.luKind [Sel.s] hclosed
      simpa [evalSel] using hvals
    · exact absurd hdir hextra
  · rintro rfl
    refine ⟨hmem, ?_⟩
    unfold luTile
    rw [tile_apply, hlu]
    rfl

theorem exitHeadB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitHeadB κ = true) (r : Row)
    (hlive : D.keyOf r.t ∈ D.liveKeys) (hextras : ∀ v ∈ D.extras, v ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) yp = {D.head (D.keyOf r.t)} := by
  unfold exitHeadB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hf, hc⟩, hsites⟩, hheads⟩ := h
  have hk := hheads _ hlive
  have hu : D.tile κ r yp = some (D.resetClass, [D.keyOf r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ yp _ hu, Finset.mem_singleton, ym_eq_opposite_yp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv ym D.resetClass _ hvo hc hnl with
      ⟨r', -, x, -, -, hsite, -⟩ | ⟨hve, -⟩
    · exact absurd rfl (hsites _ hsite)
    · have hmemf : v ∈ D.extras.filter
          fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) :=
        List.mem_filter.mpr ⟨hve, by simpa using hvo⟩
      rw [hk] at hmemf
      simpa using hmemf
  · rintro rfl
    have hmemf : D.head (D.keyOf r.t) ∈
        D.extras.filter fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) := by
      rw [hk]; simp
    obtain ⟨hve, hvo⟩ := List.mem_filter.mp hmemf
    exact ⟨hextras _ hve, by simpa using hvo⟩

theorem routeB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp final : Bool) (r : Row) (hr : r ∈ D.rows)
    (hb : r.b = b) (hbp : r.bp = bp) (alt : Option PTile)
    (hstock : D.stock ⊆ S.tileSet)
    (hmemc : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet)
    (hexit : final = true → D.keyOf r.t ∈ D.liveKeys)
    (hlu : final = false → D.luTile r.t ∈ S.tileSet) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, D.tile x.2.1 r ∈ S.tileSet) →
      (∀ x ∈ l, x.2.2 = Mode.choice →
        Entry.tiles ((x.1, D.tile x.2.1 r), alt) = D.choiceTiles r.s b) →
      D.routeB b bp final occ l = true → ∀ last, l.getLast? = some last →
      RouteOKC S (selIndex S) occ.toFinset
        (l.map (D.slotEntry r alt) ++ [(D.exitMove final last.1 r, none)]) := by
  intro l
  induction l with
  | nil => intro occ _ _ h; simp [routeB] at h
  | cons x rest ih =>
      intro occ hmem hopt h last hlast
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hfresh, hexitB⟩, hothers⟩ := h
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, RouteOKC,
            and_true]
          refine ⟨if final then yp else zp, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases final <;> rfl
          · cases final <;> simpa [exitMove, slotEntry] using hfresh
          · cases final with
            | false =>
                rw [if_neg (by decide)] at hexitB
                exact D.exitLUB_sound S hS hfor hC x.2.1 hexitB r (hlu rfl)
            | true =>
                rw [if_pos rfl] at hexitB
                exact D.exitHeadB_sound S hS hfor hC x.2.1 hexitB r (hexit rfl)
                  (fun v hv => hstock ((D.mem_stock v).2 (Or.inr hv)))
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
      | cons y rest' =>
          have hlast' : (y :: rest').getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨hpos, hfresh⟩, hrecv⟩, hothers⟩, hrest⟩ := h
          simp only [List.map_cons, List.cons_append, RouteOKC]
          refine ⟨⟨routeDirection x.1 y.1, hpos, ?_, ?_, ?_⟩, ?_⟩
          · simpa [slotEntry] using hfresh
          · show indexedIncoming S (selIndex S) (D.tile x.2.1 r) _ =
              Entry.tiles (D.slotEntry r alt y)
            cases hm : y.2.2 with
            | plain =>
                rw [hm, Bool.or_eq_true] at hrecv
                have hy := hmem y (by simp)
                rcases hrecv with hrecv | hrecv
                · rw [D.uniqueB_sound S hS hfor hC _ x.2.1 y.2.1 hrecv r hy]
                  simp [slotEntry, hm, Entry.tiles]
                · rw [D.uniqueRowB_sound S hS hfor hC hfun b bp _ x.2.1 y.2.1 hrecv r hr hb hbp hy]
                  simp [slotEntry, hm, Entry.tiles]
            | choice =>
                rw [hm] at hrecv
                rw [D.choiceB_sound S hS hfor hC b _ x.2.1 hrecv r hr hmemc]
                have := hopt y (by simp) hm
                rw [show D.slotEntry r alt y = ((y.1, D.tile y.2.1 r), alt) by
                  simp [slotEntry, hm]]
                exact this.symm
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
          · have := ih (x.1 :: occ) (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              (fun z hz => hopt z (List.mem_cons_of_mem _ hz)) hrest last hlast'
            simpa [List.toFinset_cons, slotEntry] using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

theorem WF.slot_mem_stock (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) :
    D.tile x.2.1 (D.rowOf s b a) ∈ D.stock :=
  D.tile_mem_stock _ (hW.rowOf_mem s hs b a) x hx

/-- The entry set of the choice cell is the set of option tiles. -/
theorem WF.choice_tiles (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) (hc : x.2.2 = Mode.choice) :
    Entry.tiles ((x.1, D.tile x.2.1 (D.rowOf s b a)), D.altOf s b a) = D.choiceTiles s b := by
  have hk : x.2.1 = D.choiceKind b (D.pick s b a).1 := by
    have := List.all_eq_true.mp (hW.choice b (D.pick s b a).1) x hx
    simpa [hc] using this
  rw [hk]
  unfold choiceTiles altOf rowOf pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩
  · rw [ho]; cases a <;> simp [Entry.tiles]
  · rw [ho]
    cases a <;> simp [Entry.tiles] <;> exact Finset.pair_comm _ _

theorem driver_step_val (hW : D.WF) (s : Fin D.n) (σ : Bool × Bool) :
    (D.driver.step s σ).val = (D.pick s σ.1 σ.2).2 := by
  show (if h : (D.pick s σ.1 σ.2).2 < D.n then (⟨_, h⟩ : Fin D.n) else s).val = _
  rw [dif_pos (hW.pick_lt s s.isLt σ.1 σ.2)]

theorem carried_union_parent (b final : Bool) :
    ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0} : Finset (Position 3)) =
      (occList b final).toFinset := by
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, occList,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  tauto

theorem template_positions (s : Fin D.n) (σ : Bool × Bool) :
    ((D.driver.template s σ).map fun e => e.1.1) =
      (D.slots σ.1 (D.pick s σ.1 σ.2).1).map Prod.fst := by
  show ((D.slots σ.1 _).map (D.slotEntry _ _)).map (fun e => e.1.1) = _
  rw [List.map_map]
  rfl

/-- **The SELECT driver owes only its checked shapes.**  In every
temperature-one system containing the stock whose other tiles are foreign,
every obligation of the generic pass theorem with declared choices holds. -/
theorem driver_obligations (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S) :
    D.driver.Obligations S (selIndex S) where
  head_first := by
    intro s σ
    show ((D.slots σ.1 _).map (D.slotEntry _ _)).head? = some ((pos (-1) 1 1, D.luTile s), none)
    rw [List.head?_map, hW.head]
    simp [slotEntry, hW.tile_lu, rowOf]
  nodup := by
    intro s σ final _
    rw [template_positions]
    show ((D.slots σ.1 _).map Prod.fst ++ [(D.exitMove final (pos 31 1 0) _).1]).Nodup
    rw [exitMove_fst]
    exact hW.nodup _ _ _
  route := by
    intro s σ final hlive
    obtain ⟨b, a⟩ := σ
    have hs := s.isLt
    have hr := hW.rowOf_mem s hs b a
    have hroute := D.routeB_sound S hS hfor (D.complete_of_completeB hW.complete)
      hW.optsFun_prop b (D.pick s b a).1 final (D.rowOf s b a) hr rfl rfl (D.altOf s b a) hstock
      (by
        intro o' ho'
        apply hstock
        have hr' : (⟨s, b, o'.1, o'.2⟩ : Row) ∈ D.rows := (D.mem_rows _).2 ⟨hs, ho'⟩
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (hW.choiceMem b o'.1)
        have := D.tile_mem_stock _ hr' x hx
        simp only [decide_eq_true_eq] at hxk
        rwa [hxk] at this)
      (by
        intro hf
        have := hlive hf
        simpa [driver, rowOf] using this)
      (by
        intro _
        apply hstock
        exact hW.luTile_mem _ (hW.pick_lt s hs b a))
      (D.slots b (D.pick s b a).1) (occList b final)
      (fun x hx => hstock (hW.slot_mem_stock s hs b a x hx))
      (fun x hx hc => hW.choice_tiles s hs b a x hx hc)
      (hW.routes b (D.pick s b a).1 final)
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots b (D.pick s b a).1).getLast? = some last := by
      have := hW.last b (D.pick s b a).1
      cases h : (D.slots b (D.pick s b a).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last b (D.pick s b a).1
      rw [hlast] at this
      simpa using this
    have h := hroute last hlast
    rw [hlastpos] at h
    show RouteOKC S (selIndex S) ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0}) _
    rw [carried_union_parent]
    exact h
  exit_nonfinal := by
    intro s σ σ'
    show (pos (-1) 1 1, D.luTile (D.driver.step s σ).val) =
      (Position.translate (pos (-32) 0 0) (nbr (pos 31 1 0) zp), D.luTile (D.pick s σ.1 σ.2).2)
    rw [driver_step_val hW]
    congr 1
    decide
  parent_produced := by
    intro s σ σ' final p hp
    simp only [driver, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? = some last := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      cases h : (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      rw [hlast] at this
      simpa using this
    refine ⟨D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) last,
      List.mem_map.mpr ⟨last, List.mem_of_getLast? hlast, rfl⟩, ?_⟩
    show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) last.1
    rw [hlastpos]
    decide
  separated := (selectExtent hW).separated
  exit_separated := (selectExtent hW).exit_separated
  exact := fun _ _ _ _ => exactAt_selIndex S hS _

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

theorem getD_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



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

-- source: Tile.Construction.Select.Decoder
section

set_option autoImplicit false

namespace Tile.Construction.Select.Decoder

open Tile.ATAM Tile.Construction.Select.Select

/-- Skipping a nonmatching prefix commutes with dropping that prefix.
This is an induction on the recursive elbow rewrite, independent of any
particular SELECT family or list length. -/
theorem elbowSlots_drop_of_skips {n : Nat} {slots : List Slot}
    (h : SkipsStore n slots) :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots).drop n =
      Tile.Construction.Passes.Cbp.Elbow.elbowSlots (slots.drop n) := by
  induction h with
  | zero slots => rfl
  | step a b c rest n noMatch tail ih =>
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch]
      simpa only [Bool.false_eq_true, if_false, List.drop_succ_cons] using ih

/-- After the eight unchanged source slots, the head is the commit cell at
`(0,-1,0)`, with the store bond moved by `saKind` and choice mode retained. -/
theorem odd_elbow_commit_head (d : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.oddData d).elbow.slots false bp).drop 8).head? =
      some (pos 0 (-1) 0,
        Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
            d).choiceKind false bp),
        Mode.choice) := by
  change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots
    ((Tile.Construction.Family.Select.oddData d).slots false bp)).drop 8).head? = _
  rw [elbowSlots_drop_of_skips (odd_source_skips_commit_prefix d bp)]
  fin_cases d <;> cases bp <;> rfl

/-- The transformed choice slot belongs to the source elbow shape, without
stock lookup, well-formedness assumptions, or a carried decoder premise. -/
theorem odd_elbow_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0,
      Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
          d).choiceKind false bp),
      Mode.choice) : Slot) ∈
        (Tile.Construction.Family.Select.oddData d).elbow.slots false bp := by
  exact List.mem_of_mem_drop
    (List.mem_of_mem_head? (odd_elbow_commit_head d bp))

end Tile.Construction.Select.Decoder



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The read-zero odd constructor really occurs in the elbowed source shape. -/
theorem odd_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0, commitKind d true bp, Mode.choice) : Slot) ∈
      (Tile.Construction.Family.Select.oddData d).elbow.slots false bp :=
  Tile.Construction.Select.Decoder.odd_elbow_commit_mem d bp

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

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

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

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

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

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

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

end FLCLft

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem render_face (s : PTile) (d : Direction 3) :
    renderSelect k false s (σk k d) =
      (s d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem srcSys_obligations (T : BFSelectTable) :
    T.base.data.driver.Obligations (srcSys T) (selIndex (srcSys T)) :=
  T.base.data.driver_obligations T.base.wf (srcSys T) rfl (subset_refl _)
    (fun v hv => Or.inl hv)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- Every actual option is chosen by one of the two driver acts. This is a
structural consequence of the existing one-or-two-options WF theorem. -/
theorem pick_exists (D : Data) (hW : D.WF) (s : Nat) (hs : s < D.n)
    (b : Bool) (o : Bool × Nat) (ho : o ∈ D.opts s b) :
    ∃ a : Bool, D.pick s b a = o := by
  rcases hW.opts_cases s hs b with ⟨o₀, hopt⟩ | ⟨o₀, o₁, hopt⟩
  · have heq : o = o₀ := by simpa only [hopt, List.mem_singleton] using ho
    subst o
    exact ⟨false, by simp [Data.pick, hopt]⟩
  · have heq : o = o₀ ∨ o = o₁ := by
      simpa [hopt] using ho
    rcases heq with rfl | rfl
    · exact ⟨false, by simp [Data.pick, hopt]⟩
    · exact ⟨true, by simp [Data.pick, hopt]⟩

/-- Reindex an arbitrary actual row through the installed driver's rowOf.
There is no uniqueness assertion: duplicated choices need not be identified. -/
theorem rowOf_exists (D : Data) (hW : D.WF) (r : Row) (hr : r ∈ D.rows) :
    ∃ a : Bool, D.rowOf r.s r.b a = r := by
  obtain ⟨hs, ho⟩ := (D.mem_rows r).mp hr
  obtain ⟨a, ha⟩ := pick_exists D hW r.s hs r.b (r.bp, r.t) ho
  refine ⟨a, ?_⟩
  unfold Data.rowOf
  rw [ha]

namespace Occurrence

variable {D : Data}

end Occurrence

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

theorem opts_eq (h : SameMachine D D') (s : Nat) (b : Bool) : D.opts s b = D'.opts s b := by
  unfold Data.opts; rw [h.opt_eq]

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem detRow_spec {mask : Nat} {row : List (Bool × Nat)} (h : detRow mask row = true) :
    ∃ o, row = [o] ∧ mask.testBit o.2 = true := by
  rcases row with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · simp [detRow] at h
  · exact ⟨o, rfl, h⟩
  · simp [detRow] at h

theorem detFrom_sound (mask n : Nat) :
    ∀ (ks : List Nat) (rows : List (List (Bool × Nat))) (i : Nat),
      detFrom mask n i ks rows = true → ∀ j, mask.testBit (i + j) = true → 4 ≤ ks.getD j 0 →
        i + j < n ∧ ∀ b : Bool, ∃ o, rows.getD (2 * j + b.toNat) [] = [o] ∧
          mask.testBit o.2 = true
  | [], _, _, _, j, _, hk => by simp at hk
  | k :: ks, rows, i, h, j, hm, hk => by
    simp only [detFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hm
      simp only [List.getD_cons_zero] at hk
      rcases h0 with (hn | hn) | ⟨⟨hi, hr0⟩, hr1⟩
      · rw [hm] at hn; cases hn
      · omega
      · refine ⟨by omega, fun b => ?_⟩
        cases b
        · simpa using detRow_spec hr0
        · simpa using detRow_spec hr1
    | succ j =>
      simp only [List.getD_cons_succ] at hk
      obtain ⟨hlt, hb⟩ := detFrom_sound mask n ks (rows.drop 2) (i + 1) hrest j
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hm) hk
      refine ⟨by omega, fun b => ?_⟩
      obtain ⟨o, ho, hmo⟩ := hb b
      refine ⟨o, ?_, hmo⟩
      rw [Tile.Construction.Select.ReachTable.getD_drop_two] at ho
      rw [show 2 * (j + 1) + b.toNat = 2 * j + b.toNat + 2 by omega]
      exact ho

theorem det_sound {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) :
    s < D.n ∧ ∀ b : Bool, ∃ o, D.opts s b = [o] ∧ mask.testBit o.2 = true := by
  have hk' : 4 ≤ D.keyTable.getD s 0 := hk
  obtain ⟨hn, hb⟩ := detFrom_sound mask D.n D.keyTable D.optTable 0 h s
    (by simpa using hm) hk'
  exact ⟨by simpa using hn, fun b => by simpa [Data.opts] using hb b⟩

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

theorem path_scan {D : Data} {mask : Nat} (h : detCheck D mask = true) {s t : Nat}
    {input out : List Bool} (p : OutputPath D s input out t) :
    mask.testBit s = true → D.tableScan s (lift input) = (t, out) ∧ mask.testBit t = true := by
  induction p with
  | nil s => exact fun hm => ⟨rfl, hm⟩
  | cons s b bs out t r hr hs hb hk _ ih =>
    intro hm
    obtain ⟨-, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hro : (r.bp, r.t) = o := by
      have hmem := ((D.mem_rows r).mp hr).2
      rw [hs, hb, ho] at hmem
      simpa using hmem
    have hmt : mask.testBit r.t = true := by rw [← hro] at hmo; exact hmo
    obtain ⟨hscan, hmT⟩ := ih hmt
    refine ⟨?_, hmT⟩
    simp only [lift_cons, Data.tableScan, pick_of_single ho, ← hro, hscan]

theorem row_det {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) {r : Row} (hr : r ∈ D.rows)
    (hs : r.s = s) : (r.bp, r.t) = D.pick s r.b false := by
  obtain ⟨-, hdet⟩ := det_sound h hm hk
  obtain ⟨o, ho, -⟩ := hdet r.b
  have hmem := ((D.mem_rows r).mp hr).2
  rw [hs, ho] at hmem
  rw [pick_of_single ho]
  simpa using hmem

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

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

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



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

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

/-- The `cbpNext` join data: consecutive column traces continue each other. -/
theorem scanColumn_succ (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c d : Fin word.length) (hcd : d.val = c.val + 1) :
    (scanColumn hM start word h d).state = (scanColumn hM start word h c).row.t ∧
      (scanColumn hM start word h d).writtenPrefix =
        (scanColumn hM start word h c).writtenPrefix ++ [(scanColumn hM start word h
            c).row.bp] := by
  have hs := scan_take_succ (D := D) start word c
  simp only [scanColumn]
  rw [hcd, hs]
  exact ⟨rfl, rfl⟩

end Columns

section Root

variable (root : Root)

theorem phaseTrace_succ (phase : Fin (root.content.n + 1))
    (c d : Fin (root.phaseWord phase.val).bits.length) (hcd : d.val = c.val + 1) :
    (phaseTrace root phase d).state = (phaseTrace root phase c).row.t ∧
      (phaseTrace root phase d).writtenPrefix =
        (phaseTrace root phase c).writtenPrefix ++ [(phaseTrace root phase c).row.bp] :=
  scanColumn_succ _ _ _ _ c d hcd

end Root

end Tile.Construction.Transport.TrunkTraces



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Align.PaceDeterminism
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceDeterminism

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Align.Chain (sideTable)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root SourcePiece)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- `alpaCheck` reads only `n`, the machine tables and the two header states of the table. -/
theorem alpaCheck_congr {T T' : BFTable} (hn : T.data.n = T'.data.n)
    (hk : T.data.keyTable = T'.data.keyTable) (ho : T.data.optTable = T'.data.optTable)
    (ha : T.alignStart = T'.alignStart) (hp : T.paceStart = T'.paceStart) :
    alpaCheck (recTree T.data) T = alpaCheck (recTree T'.data) T' := by
  unfold alpaCheck detAt detCheck recTree
  rw [hn, hk, ho, ha, hp]

theorem check_0e : alpaCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel

/-- The parity-`o` table of each side has the machine tables and header states of the
parity-`e` table of that side. -/
theorem check_0o : alpaCheck (recTree BF0o.data) (sideTable 0 true) = true :=
  (alpaCheck_congr (T := sideTable 0 true) (T' := sideTable 0 false) rfl rfl rfl rfl rfl).trans
    check_0e

theorem check_1e : alpaCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel

theorem check_1o : alpaCheck (recTree BF1o.data) (sideTable 1 true) = true :=
  (alpaCheck_congr (T := sideTable 1 true) (T' := sideTable 1 false) rfl rfl rfl rfl rfl).trans
    check_1e

theorem check_2e : alpaCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel

theorem check_2o : alpaCheck (recTree BF2o.data) (sideTable 2 true) = true :=
  (alpaCheck_congr (T := sideTable 2 true) (T' := sideTable 2 false) rfl rfl rfl rfl rfl).trans
    check_2e

theorem check_3e : alpaCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel

theorem check_3o : alpaCheck (recTree BF3o.data) (sideTable 3 true) = true :=
  (alpaCheck_congr (T := sideTable 3 true) (T' := sideTable 3 false) rfl rfl rfl rfl rfl).trans
    check_3e

theorem sideTable_alpa (side : Fin 4) (odd : Bool) :
    alpaCheck (recTree (sideTable side odd).data) (sideTable side odd) = true := by
  fin_cases side <;> cases odd
  exacts [check_0e, check_0o, check_1e, check_1o, check_2e, check_2o, check_3e, check_3o]

theorem detAt_spec {t : Tile.Checker.IndexTree.T Rec} {D : Data} {s : Nat}
    (h : detAt t D s = true) : ∃ mask : Nat, detCheck D mask = true ∧ mask.testBit s = true := by
  unfold detAt at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, h.1, h.2⟩

theorem alpa_spec {t : Tile.Checker.IndexTree.T Rec} {T : BFTable} (h : alpaCheck t T = true) :
    detAt t T.data T.alignStart = true ∧ detAt t T.data T.paceStart = true := by
  unfold alpaCheck at h
  rw [Bool.and_eq_true] at h
  exact h

theorem phaseStart_cases (T : BFTable) (j i : Nat) :
    (T.phaseStart j i).val = T.alignStart ∨ (T.phaseStart j i).val = T.paceStart := by
  unfold BFTable.phaseStart
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every phase start of a root has a deterministic active closure. -/
theorem phaseStart_det (root : Root) (phase : Nat) :
    ∃ mask : Nat,
      detCheck (sideTable root.side (root.phaseParity phase)).data mask = true ∧
        mask.testBit (root.phaseStart phase) = true := by
  obtain ⟨ha, hp⟩ := alpa_spec (sideTable_alpa root.side (root.phaseParity phase))
  have e : root.phaseStart phase =
      ((sideTable root.side (root.phaseParity phase)).phaseStart root.chosen.val phase).val := rfl
  rw [e]
  rcases phaseStart_cases (sideTable root.side (root.phaseParity phase)) root.chosen.val phase
    with hs | hs
  · rw [hs]; exact detAt_spec ha
  · rw [hs]; exact detAt_spec hp

theorem row_ext {r r' : Row} (hs : r.s = r'.s) (hb : r.b = r'.b)
    (h : (r.bp, r.t) = (r'.bp, r'.t)) : r = r' := by
  cases r; cases r'
  simp only [Prod.mk.injEq] at h
  simp_all

/-- **Every installed column trace of a phase of a root has the canonical row.** -/
theorem column_row (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    tr.row = (phaseTrace root phase c).row := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity phase.val)
  obtain ⟨mask, hdet, hm⟩ := phaseStart_det root phase.val
  have p := hM.outputPath tr.path
  obtain ⟨hscan, hmT⟩ := path_scan hdet p hm
  have hrun := Tile.Construction.Transport.TrunkTraces.phase_run root phase
  have hdrop := Tile.Construction.Transport.TrunkTraces.scanRun_drop hrun c.val
  rw [List.drop_eq_getElem_cons c.isLt, hscan] at hdrop
  have hk : 4 ≤ (sideTable root.side (root.phaseParity phase.val)).data.keyOf tr.state :=
    hdrop.2.1
  have hr := hM.rows_eq ▸ tr.row_mem
  have hdet' := row_det hdet hmT hk hr tr.source_eq
  have hfst : (sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val)) =
      (tr.state, tr.writtenPrefix) := hscan
  have hst : ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 =
      tr.state := by rw [hfst]
  have hcs : (phaseTrace root phase c).row.s =
      ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
        (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 := rfl
  have hcan : ((phaseTrace root phase c).row.bp, (phaseTrace root phase c).row.t) =
      (sideTable root.side (root.phaseParity phase.val)).data.pick
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
          (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1
        ((root.phaseWord phase.val).bits[c.val]'c.isLt) false := rfl
  apply row_ext
  · rw [hcs, hst]
    exact tr.source_eq
  · exact tr.read_eq
  · rw [hdet', hcan, hst, tr.read_eq]

end Tile.Construction.Align.PaceDeterminism



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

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
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.BirthChain
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

namespace Tile.Construction.Tower.BirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior binding at `p` moves to a later occurrence `c` whose prior family extends `p`'s. -/
theorem selectedRootBindingPrior_mono {p c : history.NonseedOccurrence}
    {prev' : Prior history p} {prev : Prior history c}
    (hp : history.rank p < history.rank c)
    (hagree : ∀ c' (h : history.rank c' < history.rank p), prev' c' h = prev c' (lt_trans h hp))
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev' root) : SelectedRootBindingPrior prev root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, lt_trans hs hp, lt_trans ht hp, hsel,
    ?_, ?_, rest⟩
  · rw [← hagree selected hs]; exact hrs
  · rw [← hagree terminal ht]; exact hrt

end Tile.Construction.Tower.BirthChain



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

/-- The dispatch source piece of a CBP station, placed by its frame. -/
theorem station_dispatch (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c) (f : NativeFrame) :
    ((Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.cbpStation root phase c
        trace).moves.map
        fun m => (f.place m.1, m.2)) =
      stationMoves root.side (root.phaseParity phase.val) f
        (root.phaseWord phase.val).bits.length c.val trace.row := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, stationMoves,
      List.map_map]
  rfl

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.ChoiceCut
section

set_option autoImplicit false

namespace Tile.Construction.Tower.ChoiceCut

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

theorem any_of_take (xs : List Slot) (n : Nat)
    (hit : (xs.take n).any isChoice = true) : xs.any isChoice = true := by
  calc
    xs.any isChoice = ((xs.take n) ++ xs.drop n).any isChoice := by
      rw [List.take_append_drop]
    _ = true := by simp only [List.any_append,hit,Bool.true_or]

/-- Only six original slots are reduced: the read-one choice is index 5
for each original even/odd side and each written bit. -/
theorem read_one_short_prefix (side : Fin 4) (odd written : Bool) :
    (((if odd then Tile.Construction.Family.Select.oddData side else
                    Tile.Construction.Family.Select.evenData side).slots
      true written).take 6).any isChoice = true := by
  fin_cases side <;> cases odd <;> cases written <;> rfl

/-- The geometric/kind elbow rewrite retains every slot's mode. -/
theorem elbow_any_choice (xs : List Slot) :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).any isChoice = xs.any isChoice := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b tail₂ =>
          cases tail₂ with
          | nil => rfl
          | cons c rest =>
              by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
              · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_pos hit]
                rfl
              · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_neg hit]
                change (isChoice a ||
                  (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest)).any isChoice) =
                  (isChoice a || (b :: c :: rest).any isChoice)
                exact congrArg (fun q : Bool => isChoice a || q) ih

/-- Every actual installed shape contains a choice mode. Read-zero reuses
the existing installed commit facts; read-one uses only its short prefix. -/
theorem cbp_slots_any_choice (side : Fin 4) (odd read written : Bool) :
    ((cbpData side odd).slots read written).any isChoice = true := by
  cases read with
  | false =>
      apply List.any_eq_true.mpr
      cases odd with
      | false =>
          refine ⟨(Tile.Construction.Select.Select.pos 0 (-1) 0,
            Tile.Construction.Native.SelectClassifier.commitKind side false written,Mode.choice),?_,
                rfl⟩
          exact List.mem_of_getElem?
            (Tile.Construction.Native.SelectClassifier.even_commit_getElem side written)
      | true =>
          exact ⟨_,Tile.Construction.Native.SelectClassifier.odd_commit_mem side written,rfl⟩
  | true =>
      cases odd with
      | false =>
          exact any_of_take _ 6 (read_one_short_prefix side false written)
      | true =>
          change (Tile.Construction.Passes.Cbp.Elbow.elbowSlots
              ((Tile.Construction.Family.Select.oddData side).slots true written)).any
            isChoice = true
          rw [elbow_any_choice]
          exact any_of_take _ 6 (read_one_short_prefix side true written)

theorem last_cut_choice (xs : List Slot) (i : Nat)
    (last : i+1 = xs.length) (hit : xs.any isChoice = true) :
    (xs.take (i+1)).any isChoice = true := by
  rw [last,List.take_length]
  exact hit

theorem cbpStation_moves_length (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (Dispatch.SourcePiece.cbpStation root phase column trace).moves.length =
      ((cbpData root.side (root.phaseParity phase.val)).slots trace.row.b trace.row.bp).length := by
  simp only [Dispatch.SourcePiece.moves,List.length_map]

theorem cbpStation_last_cut (root : Dispatch.Root) (phase : Fin (root.content.n+1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) (i : Nat)
    (last : i+1 = (Dispatch.SourcePiece.cbpStation root phase column trace).moves.length) :
    (Dispatch.SourcePiece.cbpStation root phase column trace).choiceReached i = true := by
  exact last_cut_choice _ _ (last.trans (cbpStation_moves_length root phase column trace))
    (cbp_slots_any_choice root.side (root.phaseParity phase.val) trace.row.b trace.row.bp)

theorem dispatch_last_choice (r : Dispatch.Occurrence) (root : Dispatch.Root)
    (phase : Fin (root.content.n+1)) (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (station : r.source = .cbpStation root phase column trace)
    (last : r.index.val+1 = r.source.moves.length) : r.choice.isSome = true := by
  have cut := cbpStation_last_cut root phase column trace r.index.val
    (by simpa only [station] using last)
  exact r.choice_eq.trans (by simpa only [station] using cut)

end Tile.Construction.Tower.ChoiceCut



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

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

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Tower.BirthStep
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- **B5 along a `dispatch` edge**: the parent's prior binding, moved up. -/
theorem dispatch_root {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    {c : history.NonseedOccurrence} (hc : history.rank c = n)
    (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c)
    (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hbefore : (prevOf T c hc parent hp).source = .dispatch before)
    (hedge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    SelectedRootBindingPrior (prevOf T c hc) after.source.root := by
  have hdata := T.2 parent (hc ▸ hp)
  have hb : (T.1 parent (hc ▸ hp)).source = .dispatch before := hbefore
  have hbind := hdata.1 before hb
  rw [← Tile.Construction.Dispatch.Anchor.root_of_successor hedge]
  exact selectedRootBindingPrior_mono hp (fun _ _ => rfl) hbind

end Tile.Construction.Tower.BirthStep



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- **The edge data of every tower registration.** -/
theorem back (T : Tower raw n) (a : history.NonseedOccurrence) (ha : history.rank a < n) :
    (∃ x, (raw.parent a).atom.ref = .seed x ∧
      (T.1 a ha).source.Initial (raw.parent a).atom.ref (.birth (history.rank a))) ∨
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank a),
      AuthSourceEdge (.birth (history.rank a)) (T.1 p (lt_trans hp ha)).source
        (T.1 a ha).source := by
  obtain ⟨-, hs, hb⟩ := (T.2 a ha).2.1
  cases href : (raw.parent a).atom.ref with
  | seed x =>
    left
    refine ⟨x, rfl, ?_⟩
    have h := hs x href
    rw [href] at h
    exact h
  | birth m =>
    right
    obtain ⟨p, hp, -, he⟩ := hb m href
    exact ⟨p, hp, he⟩

section Receiver

variable {ctx : ReceiverContext code}

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Dispatch.GuideOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- **Dispatch station ancestry.** -/
theorem station_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (d : Occurrence), (T.1 a ha).source = .dispatch d →
      ∀ (root : Root) (ph : Fin (root.content.n + 1))
        (col : Fin (root.phaseWord ph.val).bits.length)
        (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
          (root.phaseWord ph.val).bits col),
        d.source = .cbpStation root ph col tr →
      ∀ j, j < col.val → DLast T root ph.val j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk d hs root ph col tr hd j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | selectDispatch before choice _ root' phase' column' trace' piece body last word sender job
        version anchor side parity frame phaseZero columnZero first pending =>
      rw [piece] at hd
      cases hd
      omega
    | dispatch before _ edge =>
      rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refine, choice⟩ |
        ⟨join, last, first, choice⟩ | ⟨branch⟩
      · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph col tr
          (source.trans hd) j hj
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at refine
        split at refine
        next root₀ ph₀ col₀ tr₀ root' ph' col' tr' hb hc =>
          rw [hd] at hc
          cases hc
          obtain ⟨hroot, hph, hcol, -⟩ := refine
          subst hroot
          have hph' : ph₀ = ph := Fin.ext hph
          subst hph'
          exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root₀ ph₀ col₀ tr₀ hb j
            (by omega)
        · exact refine.elim
      · obtain ⟨bs, hb⟩ : ∃ bs, before.source = bs := ⟨_, rfl⟩
        rw [hd, hb] at join
        cases join with
        | cbpNext _ _ c _ before' _ column control written =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp (column ▸ hj) with hlt | heq
          · exact ih (history.rank p) (hk ▸ hp) p _ rfl before hps root ph c before' hb j hlt
          · exact ⟨before, ph, c, before', ⟨p, _, hps⟩, hb, rfl, heq.symm, last⟩
        | cbpPhase _ _ next exit key step output c first trace =>
          omega
      · unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at branch
        split at branch
        next _ _ _ _ _ _ h2 =>
          rw [hd] at h2
          cases h2
        · exact branch.elim

end

end Tile.Construction.Dispatch.GuideOccupied



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- At a newly registered dispatch occurrence with no choice, the only nontrivial reference
field is its own birth ref. -/
theorem dispatch_none_bound (d : DispatchOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding, hs,
          hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Dispatch.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

open Tile.Construction.Select.ReturnRegistration (not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem phaseFrame_turn (root : Root) (k : Nat) :
    (root.phaseFrame k).turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex root.side :=
        root.frame_eq

/-- The original option path retains the exact deterministic written prefix. -/
theorem phase_prefix (root : Root) (ph : Fin (root.content.n + 1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col) :
    tr.writtenPrefix = (Tile.Construction.Transport.TrunkTraces.phaseTrace root ph
        col).writtenPrefix := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity ph.val)
  obtain ⟨mask, hdet, hm⟩ := Tile.Construction.Align.PaceDeterminism.phaseStart_det root ph.val
  have hp := hM.outputPath tr.path
  have hscan := (Tile.Construction.Passes.Out.PrefixEffect.path_scan hdet hp hm).1
  exact (congrArg Prod.snd hscan).symm

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem prior_mem_Blk (d : Occurrence) (q : Position 3)
    (h : q ∈ (d.source.moves.take d.index.val).map fun m => d.frame.place m.1) :
    q ∈ (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

/-- An occurrence registered in the tower below `c` occupies its cell before `c`. -/
theorem reg_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (e : Occurrence) (hreg : Reg T (.dispatch e : AuthSource code hcode hseed))
    (h : e.position = (history.placement c).position) : False := by
  obtain ⟨a, ha, hsa⟩ := hreg
  have hnode := (T.1 a ha).node_eq
  rw [hsa] at hnode
  have hpos : (history.placement a).position = e.position := (congrArg Prod.fst hnode).symm
  exact not_earlier_cell c a (by omega) (hpos.trans h)

end

end Tile.Construction.Dispatch.ReturnRegistration



end

-- source: Tile.Construction.Head.EvenCbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenCbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth dispatch_none_bound)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList driver carried_union_parent)

open Tile.Construction.Dispatch.ReturnRegistration (phaseFrame_turn phase_prefix prior_mem_Blk reg_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The installed active closure determines the option at the actual
column, without assuming a completed phase at a proper prefix. -/
theorem trace_opts (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col) :
    (cbpData root.side (root.phaseParity ph.val)).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
  let M := (Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity ph.val)).data
  have hm := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity ph.val)
  obtain ⟨mask,hd,hs⟩ := Tile.Construction.Align.PaceDeterminism.phaseStart_det root ph.val
  obtain ⟨scan,marked⟩ := Tile.Construction.Passes.Out.PrefixEffect.path_scan hd
      (hm.outputPath tr.path) hs
  have run := Tile.Construction.Transport.TrunkTraces.scanRun_drop
      (Tile.Construction.Transport.TrunkTraces.phase_run root ph) col.val
  rw [List.drop_eq_getElem_cons col.isLt,scan] at run
  obtain ⟨_,opts⟩ := Tile.Construction.Passes.Out.PrefixEffect.det_sound hd marked run.2.1
  obtain ⟨o,ho,_⟩ := opts tr.row.b
  have mem := ((cbpData root.side (root.phaseParity ph.val)).mem_rows tr.row).mp tr.row_mem
  rw [hm.opts_eq,tr.source_eq,ho] at mem
  have eq : (tr.row.bp,tr.row.t) = o := by simpa using mem.2
  rw [hm.opts_eq,tr.source_eq,ho,eq]

/-- The original route obligations specialize to singleton entries at an
actual deterministic dispatch row. No new finite certificate is used. -/
theorem numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows)
    (ho : (tab side).base.data.opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (tab side).base.data.keyOf r.t ∈ (tab side).base.data.liveKeys) :
    RouteOKC (srcSys (tab side)) (selIndex (srcSys (tab side)))
      (occList r.b final).toFinset
      ((route (tab side).base.data r final).map fun m => (m,none)) := by
  have hs : r.s < (tab side).base.data.n := (((tab side).base.data.mem_rows r).mp hr).1
  have hp : (tab side).base.data.pick r.s r.b false = (r.bp,r.t) :=
      Tile.Construction.Passes.Out.PrefixEffect.pick_of_single ho
  have row : (tab side).base.data.rowOf r.s r.b false = r := by
    cases r
    simp only [Data.rowOf,hp]
  have alt : (tab side).base.data.altOf r.s r.b false = none := by
    simp [Data.altOf,ho]
  have h := (srcSys_obligations (tab side)).route ⟨r.s,hs⟩ (r.b,false) final (by
    intro hf
    simpa only [driver,hp,decide_eq_true_eq] using live hf)
  simp only [driver,hp,row,alt,carried_union_parent] at h
  have entry : (tab side).base.data.slotEntry r none =
      (fun x : Slot => ((x.1,(tab side).base.data.tile x.2.1 r),none)) := by
    funext x
    dsimp only [Data.slotEntry]
    simp only [ite_self]
  rw [entry] at h
  simpa only [route,station,List.map_append,List.map_singleton,List.map_map,
    Function.comp_def] using h

/-- Extract a local step at an arbitrary ordinal, retaining exactly the
initial cut and the earlier entries. -/
theorem route_at {S : System 3 Label} {ix : PortIndex 3 Label}
    (l : List (PhysicalMove 3 Label)) (occ : Finset (Position 3))
    (h : RouteOKC S ix occ (l.map fun m => (m,none)))
    (j : Nat) (hj : j+1 < l.length) :
    ∃ out, LocalStepC S ix
      (occ ∪ ((l.take j).map Prod.fst).toFinset)
      (l[j]'(by omega)) out ((l[j+1]'hj),none) := by
  induction l generalizing occ j with
  | nil => simp at hj
  | cons x xs ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      obtain ⟨step,rest⟩ := h
      cases j with
      | zero => simpa using step
      | succ j =>
        have htail : j+1 < (y::ys).length := by simp only [List.length_cons] at hj ⊢; omega
        obtain ⟨out,ho⟩ := ih (insert x.1 occ) rest j htail
        refine ⟨out,?_⟩
        have cut : insert x.1 occ ∪ (((y::ys).take j).map Prod.fst).toFinset =
            occ ∪ (((x::y::ys).take (j+1)).map Prod.fst).toFinset := by
          ext p
          simp [List.take_succ_cons,or_assoc,or_left_comm,or_comm]
        simpa only [List.getElem_cons_succ,cut] using ho

theorem frame_nbr (f : NativeFrame) (offset p : Position 3) (e : Direction 3) :
    nbr (f.place (Position.translate offset p)) (f.direction e) =
      f.place (Position.translate offset (nbr p e)) := by
  change nbr (f.place (Position.translate offset p))
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext a
  simp [nbr,Position.translate_apply,add_comm,add_left_comm,add_assoc]

theorem frame_direction (side : Fin 4) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (e : Direction 3) :
    f.direction e = σk side e := by rw [NativeFrame.direction,hf]; rfl

/-- Pull an actual whole-stock contact back into the exact numeric source
fibre. The initial LU input is returned explicitly for vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side false ((tab side).base.data.tile x.2.1 r)) other e) :
    ∃ d : Direction 3, e = σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (srcSys (tab side)) ((tab side).base.data.tile x.2.1 r) d ∧
        other = renderSelect side false v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he,render_face] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  obtain ⟨a,ha⟩ := Tile.Construction.Orientation.SelectOccurrence.rowOf_exists _ (tab side).base.wf
      r hr
  have hbp : ((tab side).base.data.pick r.s r.b a).1 = r.bp := congrArg Row.bp ha
  have fibre := Tile.Construction.Orientation.SelectFibre.slot_star_fibre side
    ⟨r.s,(((tab side).base.data.mem_rows r).mp hr).1⟩ r.b a j x
    (by simpa only [hbp] using hx) d l (by simpa only [ha] using hl) entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (σk side d).opposite
      (some (Tile.Construction.Select.Fibres.rlab side l)) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel,Tile.Construction.Select.Fibres.rlab] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  exact ⟨v,by simpa only [ha] using hv,hvEq.symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem strip_mem (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (need : Need)
    (mem : need ∈ strip (root.phaseWord ph.val) (root.phaseFrame ph.val)) :
    need.position ∈ (AuthSource.dispatch d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have st : stage (AuthSource.dispatch d : AuthSource code hcode hseed) =
      some (.dispatch root (.cbp ph)) := by simp only [stage,piece]
  rw [st]
  exact List.mem_map.mpr ⟨need,(by simpa only [Option.elim_some,needs] using mem),rfl⟩

theorem station_last_position (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (last : d.index.val+1 = d.source.moves.length) :
    d.localMove.1 = Position.translate
      (cbpStationOrigin root.side (root.phaseParity ph.val) (root.phaseWord ph.val).bits.length
          col.val)
      (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot root.side (root.phaseParity ph.val)
      tr.row.b tr.row.bp
  have hi : d.index.val+1 = ((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b
      tr.row.bp).length := by
    simpa only [piece,SourcePiece.moves,List.length_map] using last
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl d.index.val hi
  simp only [Occurrence.localMove,piece,SourcePiece.moves,List.getElem_map,hx]
  rfl

/-- The initial producer of a later column is an actual earlier fork.
It is not generally an element of the current station's source prior. -/
theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (d : Occurrence)
    (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side (root.phaseParity ph.val)
        (root.phaseWord ph.val).bits.length col.val) (pos (-1) 1 0))) : False := by
  by_cases first : col.val = 0
  · have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece
      ⟨.parent,(root.phaseFrame ph.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩
      (by simp [strip])
    apply free
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using hm
  · obtain ⟨last,ph',col',tr',reg,ps,hph,hcol,hlast⟩ :=
      Tile.Construction.Dispatch.GuideOccupied.station_anc T (history.rank p) p (hc ▸ hp) rfl d
        registered root ph col tr piece (col.val-1) (by omega)
    apply reg_cell T c hc last reg
    have frame : last.frame = root.phaseFrame ph'.val := by
        simp only [Occurrence.frame,ps,SourcePiece.frame]
    have lastpos : last.position = (root.phaseFrame ph'.val).place
        (Position.translate (cbpStationOrigin root.side (root.phaseParity ph'.val)
          (root.phaseWord ph'.val).bits.length col'.val) (pos 31 1 0)) := by
      change last.frame.place last.localMove.1 = _
      rw [frame,station_last_position last root ph' col' tr' ps hlast]
    rw [lastpos]
    simp only [hph,hcol]
    rw [atCell]
    congr 1
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side
        (root.phaseParity ph.val)
      (root.phaseWord ph.val).bits.length (col.val-1) (by omega)
    simpa only [show col.val-1+1=col.val from by omega,
        Tile.Construction.Passes.Cbp.StationLinks.tpos] using step

theorem station_view (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (even : root.phaseParity ph.val = false) :
    (d.source.moves.map fun m => (d.frame.place m.1,m.2)) =
      (station (tab root.side).base.data tr.row).map
        (physicalMove root.side (root.phaseFrame ph.val)
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val)) := by
  simp only [Occurrence.frame,piece,SourcePiece.frame,SourcePiece.moves,even,even_data,
    station,List.map_map,physicalMove]
  rfl

theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q ∈ (occList tr.row.b (decide (col.val+1 =
        (root.phaseWord ph.val).bits.length))).toFinset ∪
      (((station (tab root.side).base.data tr.row).take d.index.val).map Prod.fst).toFinset)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length
          col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hcut
    rcases hcut with rfl | rfl | rfl
    · exact producer_occupied T c hc p hp d registered root ph col tr piece free
        (by simpa only [even] using atCell)
    · apply free
      have mem : (⟨.read col.val ((root.phaseWord ph.val).bits.get col),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord ph.val).bits.get
                col)))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _
          mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
      rfl
    · apply free
      have mem : (⟨.exit col.val (decide (col.val+1 = (root.phaseWord ph.val).bits.length)),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (col.val+1 = (root.phaseWord ph.val).bits.length))))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _
          mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
      rfl
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
    have view := station_view d root ph col tr piece even
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst) view
    simp only [← List.map_take,List.map_map] at taken
    change _ ∈ ((d.source.moves.take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    rw [taken]
    refine List.mem_map.mpr ⟨m,hm,?_⟩
    simp only [Function.comp_apply,physicalMove,Prod.fst,hq]

theorem last_live (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (last : col.val+1 = (root.phaseWord ph.val).bits.length) :
    (cbpData root.side (root.phaseParity ph.val)).keyOf tr.row.t =
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId (root.phaseKey ph.val) := by
  have same : col = (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).column := by
    apply Fin.ext
    have := (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).final
    omega
  rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr,same]
  exact (Tile.Construction.Transport.TrunkTraces.phaseExit root ph).live

theorem key_live (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hkey : key = .align ∨ key = .pace ∨ key = .fup) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key ∈
        (cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
  rcases hkey with
      rfl | rfl | rfl <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

theorem phase_key (root : Root) (ph : Nat) :
    root.phaseKey ph = .align ∨ root.phaseKey ph = .pace ∨ root.phaseKey ph = .fup := by
  unfold Root.phaseKey
  split_ifs <;> simp

/-- The actual raw child is the complete next move of the original numeric
route, including its correct final/nonfinal exit. -/
theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    let D := (tab root.side).base.data
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((tab root.side).base.data.slots tr.row.b tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,even,even_data]
        have hi : d.index.val < ((tab root.side).base.data.slots tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side false next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out := by
  dsimp only
  let D := (tab root.side).base.data
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val
  let F := root.phaseFrame ph.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have view := station_view d root ph col tr piece even
  have current : (d.position,d.tile) = physicalMove root.side F O
      (x.1,D.tile x.2.1 tr.row) := by
    have h := congrArg (fun l => l[d.index.val]?) view
    have hx' : ((tab root.side).base.data.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
    simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,
      station,List.getElem?_map,hx',Option.map_some] at h
    exact Option.some.inj h
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,even,even_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect root.side false (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [even,even_data] using tr.row_mem
  obtain ⟨e,he,hrecv⟩ := contact_numeric root.side tr.row hr d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [fr,frame_direction root.side F (phaseFrame_turn root ph.val)]
    exact he.symm
  have native : (history.placement c).position = F.place (Position.translate O (nbr x.1 e)) := by
    have posCurrent : d.position = F.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,posCurrent]
    change nbr (F.place (Position.translate O x.1)) _ = _
    rw [← dir,fr,frame_nbr]
  rcases hrecv with ⟨first,rfl⟩ | ⟨v,hv,htile⟩
  · have head := (tab root.side).base.wf.head tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) := by
      exact (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp d registered root ph col tr piece free
      (by simpa only [prod,even] using native)).elim
  · have opts : D.opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
      simpa only [even,even_data] using trace_opts root ph col tr
    have live : final = true → D.keyOf tr.row.t ∈ D.liveKeys := by
      intro hf
      have last : col.val+1 = (root.phaseWord ph.val).bits.length := of_decide_eq_true hf
      rw [show D.keyOf tr.row.t = Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
          (root.phaseKey ph.val) by
        simpa only [even,even_data] using last_live root ph col tr last]
      simpa only [even,even_data] using key_live root.side (root.phaseParity ph.val)
        (root.phaseKey ph.val) (phase_key root ph.val)
    have cert := numeric_route root.side tr.row hr opts final live
    have hi : d.index.val+1 < (route D tr.row final).length := by
      change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
      simp only [route,station,List.length_append,List.length_map,List.length_singleton]
      omega
    obtain ⟨out,step⟩ := route_at (route D tr.row final) _ cert d.index.val hi
    have cur : (route D tr.row final)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
      have opt : (route D tr.row final)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
        unfold route
        rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
        simp only [station,List.getElem?_map]
        have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
        rw [hx']
        rfl
      rw [List.getElem?_eq_getElem (by omega)] at opt
      exact Option.some.inj opt
    rw [cur] at step
    have incoming : v ∈ indexedIncoming (srcSys (tab root.side))
        (selIndex (srcSys (tab root.side))) (D.tile x.2.1 tr.row) e := by
      rw [(exactAt_selIndex (srcSys (tab root.side)) rfl _ e)]
      exact hv
    have forced : e = out := by
      by_contra notOut
      rcases step.other e notOut with occupied | empty
      · apply occupied_excluded T c hc p hp d registered root ph col tr piece even free
          (nbr x.1 e) _ native
        change _ ∈ (occList tr.row.b final).toFinset ∪
          (((station D tr.row ++ [D.exitMove final (pos 31 1 0) tr.row]).take d.index.val).map
              Prod.fst).toFinset at occupied
        rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                Nat.le_of_lt bound)] at occupied
        exact occupied
      · rw [empty] at incoming
        exact Finset.notMem_empty _ incoming
    subst e
    have target : v = ((route D tr.row final)[d.index.val+1]'hi).2 := by
      rw [step.receivers,Entry.tiles] at incoming
      exact Finset.mem_singleton.mp incoming
    refine ⟨out,?_,?_,?_,dir.symm⟩
    · simpa only [physicalMove,Prod.fst,step.position] using native
    · rw [htile,target]
    · rw [hlocal]
      have h := congrArg (Position.translate O) step.position
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Source geometry plus the actual positive birth bond gives every field
of the original successor record, including the exact child's input. -/
theorem successor_of_node (before after : Occurrence)
    (graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph before after)
    (parent : after.parent = before.ref) (frame : after.frame = before.frame)
    (pred : after.predecessorLocal = before.localMove.1)
    (out : Direction 3) (adj : nbr before.localMove.1 out = after.localMove.1)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        before.tile after.tile
      (before.frame.direction out)) : SourceSuccessor before after := by
  have reverse : nbr after.localMove.1 out.opposite = before.localMove.1 := by
    rw [← adj]
    exact nbr_nbr_opposite _ _
  have input : after.inputFace = before.frame.direction out.opposite := by
    unfold Occurrence.inputFace
    rw [frame,pred,Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
  have opp : before.frame.direction out.opposite = (before.frame.direction out).opposite :=
    QuarterTurn.rotateDirection_opposite _ out
  obtain ⟨l,hp,hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  refine ⟨graph,parent,?_,?_,l,?_,?_⟩
  · simp only [Occurrence.position,Occurrence.predecessorPosition,frame,pred]
  · rw [input,Occurrence.position,frame]
    change nbr (before.frame.place after.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ before.frame.turn out.opposite) =
          before.frame.place before.localMove.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,reverse]
  · rw [input,opp]
    exact hc
  · rw [input,opp,Direction.opposite_opposite]
    exact hp

theorem take_choice_mono (xs : List Slot) (i j : Nat) (hij : i ≤ j)
    (h : (xs.take i).any Tile.Construction.Tower.ChoiceCut.isChoice = true) :
    (xs.take j).any Tile.Construction.Tower.ChoiceCut.isChoice = true := by
  apply Tile.Construction.Tower.ChoiceCut.any_of_take (xs.take j) i
  simpa only [List.take_take,Nat.min_eq_left hij] using h

theorem serial_child (d : Occurrence) (ref : EntryRef)
    (next : d.index.val+1 < d.source.moves.length)
    (mono : d.source.choiceReached d.index.val = true →
      d.source.choiceReached (d.index.val+1) = true) :
    ∃ a : Occurrence, a.ref = ref ∧ a.parent = d.ref ∧ a.source = d.source ∧
      a.index.val = d.index.val+1 ∧ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
          d a := by
  let ch : Option EntryRef := match d.choice with
    | some old => some old
    | none => if d.source.choiceReached (d.index.val+1) then some ref else none
  have eq : ch.isSome = d.source.choiceReached (d.index.val+1) := by
    cases hc : d.choice with
    | none => simp only [ch,hc]; cases d.source.choiceReached (d.index.val+1) <;> rfl
    | some old =>
      have reached : d.source.choiceReached d.index.val = true := by
        simpa only [hc,Option.isSome_some] using d.choice_eq.symm
      simpa only [ch,hc,Option.isSome_some] using (mono reached).symm
  let a : Occurrence := ⟨ref,d.ref,d.source,⟨d.index.val+1,next⟩,ch,eq⟩
  refine ⟨a,rfl,rfl,rfl,rfl,?_⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
  cases hc : d.choice with
  | some old => simp only [hc,a,ch]
  | none =>
    simp only [hc,a,ch]
    cases d.source.choiceReached (d.index.val+1) <;> simp

theorem serial_bound (d a : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (same : a.source = d.source) (next : a.index.val = d.index.val+1)
    (step : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep d a)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p)
    (node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile)) :
    (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,oldbind,oldpast⟩ := before
  refine ⟨href,?_,?_⟩
  · cases old : d.choice with
    | some ref =>
      have keep : a.choice = some ref := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old] using
              step
      simp only [Occurrence.ChoiceBinding,piece,old] at oldbind
      simp only [Occurrence.ChoiceBinding,same,piece,keep]
      obtain ⟨i,hi,hm,hbind⟩ := oldbind
      refine ⟨i,by omega,hm,?_⟩
      simpa only [Occurrence.frame,same,piece,SourcePiece.frame] using hbind
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old]
                  using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · simp only [Occurrence.ChoiceBinding,none,same,piece]
      · have hit := a.choice_eq
        simp only [fresh,Option.isSome_some,same,piece] at hit
        have miss := d.choice_eq
        simp only [old,Option.isSome_none,piece] at miss
        let xs := (cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp
        have bound : d.index.val+1 < xs.length := by
          have h := a.index.isLt
          simpa only [same,piece,SourcePiece.moves,List.length_map,next] using h
        have mode : (xs[d.index.val+1]'bound).2.2 = Mode.choice := by
          change true = (xs.take (a.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at hit
          change false = (xs.take (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at miss
          rw [next,List.take_succ_eq_append_getElem bound,List.any_append,
            List.any_cons,List.any_nil,Bool.or_false,← miss,Bool.false_or] at hit
          exact of_decide_eq_true hit.symm
        simp only [Occurrence.ChoiceBinding,fresh,same,piece]
        refine ⟨⟨d.index.val+1,bound⟩,Nat.le_of_eq next.symm,mode,?_⟩
        rw [href]
        change history.lookup (history.rank c) = some _
        rw [history.lookup_rank]
        apply congrArg some
        apply node.symm.trans
        simp only [Occurrence.position,Occurrence.tile,Occurrence.localMove,same,piece,
          SourcePiece.moves,Occurrence.frame,SourcePiece.frame,next,List.getElem_map]
  · intro ref hr
    cases old : d.choice with
    | some r =>
      have keep : a.choice = some r := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old] using
              step
      have eq : ref = r := Option.some.inj (hr.symm.trans keep)
      subst ref
      left
      rcases oldpast r old with past | self
      · cases r <;> first | trivial | exact lt_trans past hp
      · rw [self,oldref]
        exact hp
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep,old]
                  using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · rw [none] at hr; cases hr
      · exact Or.inr (Option.some.inj (hr.symm.trans fresh))

theorem view_at (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    (d.position,d.tile) = physicalMove root.side (root.phaseFrame ph.val)
      (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val)
      ((station (tab root.side).base.data tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
            using h)) := by
  have h := congrArg (fun l => l[d.index.val]?) (station_view d root ph col tr piece even)
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (tab root.side).base.data tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
        using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  exact Option.some.inj h

theorem inherited_bound (d a : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
        (root.phaseStart ph.val))
    (key : ex.key = root.phaseKey ph.val)
    (piece : d.source = .cbpStation root ph ex.column ex.trace)
    (child : a.source = .cbpExtra root ph ex key) (keep : a.choice = d.choice)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p) :
    (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,bind,past⟩ := before
  refine ⟨href,?_,?_⟩
  · simp only [Occurrence.ChoiceBinding,child,keep]
    cases ch : d.choice with
    | none => trivial
    | some ref =>
      simp only [Occurrence.ChoiceBinding,piece,ch] at bind
      obtain ⟨i,hi,mode,hist⟩ := bind
      refine ⟨i,by have := d.index.isLt; simp only [piece,SourcePiece.moves,List.length_map]
                      at this; omega,mode,?_⟩
      simpa only [Occurrence.frame,piece,child,SourcePiece.frame] using hist
  · intro ref hr
    rw [keep] at hr
    left
    rcases past ref hr with old | self
    · cases ref <;> first | trivial | exact lt_trans old hp
    · rw [self,oldref]
      exact hp

/-- Complete original even CBP station node producer. All local ordinals,
columns and both fork exits are selected from the actual raw birth. -/
theorem even_cbp_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (tab root.side).base.data
  let F := root.phaseFrame ph.val
  let O := cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col.val
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [hs] using (prevOf T c hc p hp).choice_bound
  obtain ⟨out,hpos,htile,hadj,hdir⟩ := actual_next T c hc p hp hpar d hs root ph col tr piece even
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [hs] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rw [hdir] at originalBond
  have bound : d.index.val < (station D tr.row).length := by
    have h := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
        using h
  by_cases next : d.index.val+1 < d.source.moves.length
  · obtain ⟨a,href,hparent,same,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
      intro hit
      simp only [piece,SourcePiece.choiceReached] at hit
      change (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
        (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice = true at hit
      change (d.source.choiceReached (d.index.val+1)) = true
      simp only [piece,SourcePiece.choiceReached]
      exact take_choice_mono _ _ _ (by omega) hit)
    have aview := view_at a root ph col tr (same.trans piece) even
    have hnext : d.index.val+1 < (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
          using next
    have eqNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
    rw [eqNext] at hpos htile hadj
    have av : (a.position,a.tile) = physicalMove root.side F O
        ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index] using aview
    have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) :=
      av.trans (Prod.ext hpos.symm htile.symm)
    have localA : a.localMove.1 = Position.translate O
        ((station D tr.row)[d.index.val+1]'hnext).1 := by
      simp only [Occurrence.localMove,same,piece,SourcePiece.moves,even,even_data,index,
        station,List.getElem_map]
      rfl
    have pred : a.predecessorLocal = d.localMove.1 := by
      simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
        same,Nat.add_sub_cancel,Occurrence.localMove]
      rfl
    have succ := successor_of_node d a (.serial d a same.symm index chstep) hparent
      (by simp only [Occurrence.frame,same]) pred out (localA ▸ hadj)
      (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
    exact ⟨a,succ,href,hparent,serial_bound d a root ph col tr piece same index chstep c p hp
      href before node,node⟩
  · have last : d.index.val+1 = d.source.moves.length := by have := d.index.isLt; omega
    have lastS : d.index.val+1 = (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,even,even_data,station,List.length_map]
          using last
    have exitNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        D.exitMove final (pos 31 1 0) tr.row := by
      simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
          List.getElem_cons_zero]
    rw [exitNext] at hpos htile hadj
    have fork := station_last_position d root ph col tr piece last
    rw [even] at fork
    by_cases colLast : col.val+1 = (root.phaseWord ph.val).bits.length
    · have fin : final = true := by simp only [final,colLast,decide_true]
      rw [fin] at hpos htile hadj
      let ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val) :=
        ⟨col,colLast,tr,root.phaseKey ph.val,last_live root ph col tr colLast⟩
      have choice : d.choice.isSome = true := Tile.Construction.Tower.ChoiceCut.dispatch_last_choice
          d root ph col tr piece last
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpExtra root ph ex rfl,
        ⟨0,by simp only [SourcePiece.moves,CbpExit.extraMoves,List.length_singleton]; omega⟩,
        d.choice,choice⟩
      have aframe : a.frame = F := rfl
      have alocal : a.localMove = (Position.translate O (D.exitMove true (pos 31 1 0) tr.row).1,
          renderSelect root.side false (D.exitMove true (pos 31 1 0) tr.row).2) := by
        simp only [a,Occurrence.localMove,SourcePiece.moves,CbpExit.extraMoves,
            List.getElem_cons_zero,
          ex,even,even_data,Data.exitMove,ite_true]
        have cell : nbr (pos 31 1 0) yp = Tile.Checker.TreeStock.pos 31 2 0 := by decide
        rw [cell]
        rfl
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,alocal]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex,even]
        rfl
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpReset root ph ex rfl) last rfl (by
          simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (by rw [alocal]; exact hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,inherited_bound d a root ph ex rfl piece rfl rfl c p hp rfl before,node⟩
    · have nextCol : col.val+1 < (root.phaseWord ph.val).bits.length := by have := col.isLt; omega
      let col' : Fin (root.phaseWord ph.val).bits.length := ⟨col.val+1,nextCol⟩
      let tr' := Tile.Construction.Transport.TrunkTraces.phaseTrace root ph col'
      have control : tr'.state = tr.row.t := by
        rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).1
      have written : tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
        rw [phase_prefix root ph col tr,Tile.Construction.Align.PaceDeterminism.column_row root ph
            col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).2
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpStation root ph col' tr',
        ⟨0,by
          have hh := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good root.side
              (root.phaseParity ph.val)).head tr'.row.b tr'.row.bp
          obtain ⟨x,hx,_,_⟩ := hh
          have : 0 < ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).length :=
            List.length_pos_of_mem (List.mem_of_mem_head? hx)
          simpa only [SourcePiece.moves,List.length_map] using this⟩,
        none,by
          change false = (((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).take 1).any _
          have hh : ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).head? =
              some (pos (-1) 1 1,(cbpData root.side (root.phaseParity ph.val)).luKind,
                  Mode.plain) := by
            simpa only [even,even_data] using ((tab root.side).base.wf.head tr'.row.b tr'.row.bp)
          cases hx : (cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b tr'.row.bp with
          | nil => simp [hx] at hh
          | cons x xs =>
            simp only [hx,List.head?_cons,Option.some.injEq] at hh
            rw [hh]
            rfl⟩
      have fin : final = false := by simp only [final,colLast,decide_false]
      rw [fin] at hpos htile hadj
      have aframe : a.frame = F := rfl
      have headAt := (tab root.side).base.wf.head tr'.row.b tr'.row.bp
      rw [List.head?_eq_getElem?] at headAt
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1),
          renderSelect root.side false (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,Occurrence.localMove,SourcePiece.moves,even,even_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,SourcePiece.moves,List.length_map,even,even_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) := by
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans headAt)
        rw [hx]
        rw [(tab root.side).base.wf.tile_lu tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin root.side false (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side false _ col'.val
            col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side false _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,even]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side false _ col.val
            nextCol).symm
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpNext root ph col col' tr tr' rfl control written) last
            rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,
            piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (localPos ▸ hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,dispatch_none_bound a c rfl rfl,node⟩

/-- Every actual birth with an even dispatch CBP station as its registered
raw parent is admitted. The parity equation is only this original source
constructor's internal branch discriminator. -/
theorem raw_even_cbp_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (even : root.phaseParity ph.val = false) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,parent,bound,node⟩ :=
    even_cbp_station_node T c hc p hp hpar d hs root ph col tr piece even
  have before := (prevOf T c hc p hp).choice_bound
  rw [hs] at before
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans before.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' eq
    cases eq
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

end

end Tile.Construction.Head.EvenCbpRegistration



end

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth dispatch_none_bound)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Dispatch.ReturnRegistration (prior_mem_Blk reg_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The actual source views in both parities are the same placed slot
construction. In particular, the odd view already contains the elbow. -/
theorem station_view (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) :
    (d.source.moves.map fun m => (d.frame.place m.1,m.2)) =
      Tile.Construction.Passes.Cbp.StationLinks.stationMoves root.side (root.phaseParity ph.val)
          d.frame
        (root.phaseWord ph.val).bits.length col.val tr.row := by
  rw [piece]
  exact Tile.Construction.Passes.Cbp.StationLinks.station_dispatch root ph col tr d.frame

namespace Elbow

/-- All four installed sides have these same symbolic shape constructors;
only their row-machine objects differ. No row list is expanded. -/
theorem source_slots (side : Fin 4) (read write : Bool) :
    (Tile.Construction.Family.Select.oddData side).slots read write = BF0o.slots read write := by
  fin_cases side <;> rfl

/-- The untouched source suffix has three structural regions: the
west store column above height one, the far guide, and the eastern route.
This projects scalar coordinates of the original shapes only. -/
theorem tail_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11) :
    (x.1 0 = -1 ∧ 2 ≤ x.1 2) ∨ 17 ≤ x.1 1 ∨ 2 ≤ x.1 0 := by
  rw [source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- At an actual dispatch column, row validity, singleton options and the
terminal key are all supplied by the original installed trace. -/
theorem actual_numeric_route (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (odd : root.phaseParity ph.val = true) :
    RouteOKC (numeric_system root.side) (selIndex (numeric_system root.side))
      (occList tr.row.b (decide (col.val+1 = (root.phaseWord ph.val).bits.length))).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData root.side).elbow tr.row
        (decide (col.val+1 = (root.phaseWord ph.val).bits.length))).map fun m => (m,none)) := by
  have hr : tr.row ∈ (Tile.Construction.Family.Select.oddData root.side).rows := by
    have h := tr.row_mem
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,
        Tile.Construction.Passes.Cbp.Elbow.rows_elbow] using h
  have ho : (Tile.Construction.Family.Select.oddData root.side).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
    have h := Tile.Construction.Head.EvenCbpRegistration.trace_opts root ph col tr
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.opts,
        Data.keyOf,Data.elbow] using h
  apply numeric_route root.side tr.row hr ho
  intro hf
  have last : col.val+1 = (root.phaseWord ph.val).bits.length := of_decide_eq_true hf
  have key : (Tile.Construction.Family.Select.oddData root.side).keyOf tr.row.t =
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId (root.phaseKey ph.val) := by
    simpa only [odd,Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.opts,
        Data.keyOf,Data.elbow] using
      Tile.Construction.Head.EvenCbpRegistration.last_live root ph col tr last
  rw [key]
  have keys : (Tile.Construction.Family.Select.oddData root.side).liveKeys = [0,1,2,3] := by
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.cbpData,if_true,Data.elbow] using
        Tile.Construction.Passes.Cbp.Keys.installed_liveKeys root.side true
  rw [keys]
  have phase : root.phaseKey ph.val = .align ∨ root.phaseKey ph.val = .pace ∨
      root.phaseKey ph.val = .fup := by
    unfold Root.phaseKey
    split_ifs <;> simp
  rcases phase with
      h | h | h <;> rw [h] <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

theorem odd_data (side : Fin 4) : cbpData side true =
    (Tile.Construction.Family.Select.oddData side).elbow := by
  simp only [cbpData,if_true]

theorem tile_lu (side : Fin 4) (r : Row) :
    (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).elbow.luKind r =
      (Tile.Construction.Family.Select.oddData side).elbow.luTile r.s := by
  exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu r

end Elbow

/-- Actual whole-star contact is pulled back to the installed odd numeric
system; the initial input remains explicit for actual vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side true ((Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r))
          other e) :
    ∃ d : Direction 3, e = Tile.Construction.Labels.SelExhaustion.σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (Elbow.numeric_system side) ((Tile.Construction.Family.Select.oddData
            side).elbow.tile x.2.1 r) d ∧
        other = renderSelect side true v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : Tile.Construction.Labels.SelExhaustion.σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he] at hface
  unfold renderSelect at hface
  rw [Tile.Construction.Frames.Frozen.tile_apply,Tile.Construction.Labels.SelExhaustion.σk_symm]
      at hface
  simp only [GlueLift.liftTile_apply,Option.map_map,Function.comp_def] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  have fibre := Tile.Construction.Odd.SlotReceiver.slot_star_fibre side r hr j x hx d l hl entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (Tile.Construction.Family.SelectSpelling.spell side (true,l)))) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  obtain ⟨hv,hrecv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,?_,hvEq.symm⟩
  apply mem_incomingTiles.mpr
  refine ⟨hv,?_⟩
  change 0 < physics.bond (v d.opposite) (((Tile.Construction.Family.Select.oddData side).elbow.tile
      x.2.1 r) d)
  rw [hrecv,hl]
  simp [GluePhysics.bond,physics]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- No cell of the original numeric route cut can be the fresh raw child.
The producer cell in a later column is obtained from its actual strict
Tower ancestor; the two guard cells are original strip requirements. -/
theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr)
    (free : (history.placement c).position ∉
      (AuthSource.dispatch d : AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q ∈ (occList tr.row.b (decide (col.val+1 =
        (root.phaseWord ph.val).bits.length))).toFinset ∪
      (((Tile.Construction.Head.EvenCbpRegistration.station
        (cbpData root.side (root.phaseParity ph.val)) tr.row).take d.index.val).map
            Prod.fst).toFinset)
    (atCell : (history.placement c).position = (root.phaseFrame ph.val).place
      (Position.translate (cbpStationOrigin root.side (root.phaseParity ph.val)
        (root.phaseWord ph.val).bits.length col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hcut
    rcases hcut with rfl | rfl | rfl
    · exact Tile.Construction.Head.EvenCbpRegistration.producer_occupied T c hc p hp d registered
        root ph col tr piece free atCell
    · apply free
      have mem : (⟨.read col.val ((root.phaseWord ph.val).bits.get col),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord ph.val).bits.get
                col)))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := Tile.Construction.Head.EvenCbpRegistration.strip_mem
        (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _ mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
      rfl
    · apply free
      have mem : (⟨.exit col.val (decide (col.val+1 = (root.phaseWord ph.val).bits.length)),
          (root.phaseFrame ph.val).place (Position.translate
            (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
                (root.phaseWord ph.val).bits.length col.val)
            (Tile.Construction.Passes.Delay.Driver.exitGuard
              (decide (col.val+1 = (root.phaseWord ph.val).bits.length))))⟩ : Need) ∈
          strip (root.phaseWord ph.val) (root.phaseFrame ph.val) := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨col,List.mem_finRange col,by simp⟩
      have hm := Tile.Construction.Head.EvenCbpRegistration.strip_mem
        (code := code) (hcode := hcode) (hseed := hseed) d root ph col tr piece _ mem
      rw [atCell]
      convert hm using 1
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
      rfl
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
    have view := station_view d root ph col tr piece
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst) view
    simp only [Tile.Construction.Passes.Cbp.StationLinks.stationMoves, ← List.map_take,List.map_map]
        at taken
    change _ ∈ ((d.source.moves.take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    have frame : d.frame = root.phaseFrame ph.val := by
      simp only [Occurrence.frame,piece,SourcePiece.frame]
    rw [taken,frame]
    obtain ⟨slot,hs,he⟩ := List.mem_map.mp
      (show m ∈ (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
          d.index.val).map
        (fun x => (x.1,(cbpData root.side (root.phaseParity ph.val)).tile x.2.1 tr.row)) from by
          simpa only [Tile.Construction.Head.EvenCbpRegistration.station,List.map_take] using hm)
    refine List.mem_map.mpr ⟨slot,hs,?_⟩
    subst m
    simp only [Function.comp_apply,Prod.fst] at hq ⊢
    rw [hq]

open Tile.Construction.Head.EvenCbpRegistration (station route successor_of_node take_choice_mono serial_child serial_bound inherited_bound station_last_position last_live)

open Tile.Construction.Dispatch.ReturnRegistration (phase_prefix)

theorem view_at (d : Occurrence) (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    (d.position,d.tile) = physicalMove root.side (root.phaseFrame ph.val)
      (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val)
      ((station (Tile.Construction.Family.Select.oddData root.side).elbow tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
            List.length_map] using h)) := by
  have view := station_view d root ph col tr piece
  have fr : d.frame = root.phaseFrame ph.val := by
    simp only [Occurrence.frame,piece,SourcePiece.frame]
  simp only [Tile.Construction.Passes.Cbp.StationLinks.stationMoves,odd,Elbow.odd_data] at view
  rw [fr] at view
  have placed : (d.source.moves.map fun m => ((root.phaseFrame ph.val).place m.1,m.2)) =
      (station (Tile.Construction.Family.Select.oddData root.side).elbow tr.row).map
        (physicalMove root.side (root.phaseFrame ph.val)
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val)) := by
    simpa only [station,List.map_map,Function.comp_def,physicalMove,renderSelect] using view
  have h := congrArg (fun l => l[d.index.val]?) placed
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (Tile.Construction.Family.Select.oddData root.side).elbow
      tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,List.length_map]
        using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  simpa only [Occurrence.position,Occurrence.tile,Occurrence.localMove,fr] using Option.some.inj h

theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    let D := (Tile.Construction.Family.Select.oddData root.side).elbow
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((Tile.Construction.Family.Select.oddData root.side).elbow.slots tr.row.b
                tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,odd,Elbow.odd_data]
        have hi : d.index.val < ((Tile.Construction.Family.Select.oddData root.side).elbow.slots
            tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out := by
  dsimp only
  let D := (Tile.Construction.Family.Select.oddData root.side).elbow
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val
  let F := root.phaseFrame ph.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have current : (d.position,d.tile) = physicalMove root.side F O
      (x.1,D.tile x.2.1 tr.row) := by
    simpa only [station,List.getElem_map] using view_at d root ph col tr piece odd
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,odd,Elbow.odd_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect root.side true (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [odd,Elbow.odd_data] using tr.row_mem
  obtain ⟨e,he,hrecv⟩ := contact_numeric root.side tr.row hr d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [fr,Tile.Construction.Head.EvenCbpRegistration.frame_direction root.side F
        (Tile.Construction.Dispatch.ReturnRegistration.phaseFrame_turn root ph.val)]
    exact he.symm
  have native : (history.placement c).position = F.place (Position.translate O (nbr x.1 e)) := by
    have posCurrent : d.position = F.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,posCurrent]
    change nbr (F.place (Position.translate O x.1)) _ = _
    rw [← dir,fr,Tile.Construction.Head.EvenCbpRegistration.frame_nbr]
  rcases hrecv with ⟨first,rfl⟩ | ⟨v,hv,htile⟩
  · have head := Elbow.head root.side tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) := by
      exact (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (Tile.Construction.Head.EvenCbpRegistration.producer_occupied T c hc p hp d registered
        root ph col tr piece free
      (by simpa only [prod,odd] using native)).elim
  · have cert := Elbow.actual_numeric_route root ph col tr odd
    have hi : d.index.val+1 < (route D tr.row final).length := by
      change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
      simp only [route,station,List.length_append,List.length_map,List.length_singleton]
      omega
    obtain ⟨out,step⟩ := Tile.Construction.Head.EvenCbpRegistration.route_at (route D tr.row final)
        _ cert d.index.val hi
    have cur : (route D tr.row final)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
      have opt : (route D tr.row final)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
        unfold route
        rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
        simp only [station,List.getElem?_map]
        have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
        rw [hx']
        rfl
      rw [List.getElem?_eq_getElem (by omega)] at opt
      exact Option.some.inj opt
    rw [cur] at step
    have incoming : v ∈ indexedIncoming (Elbow.numeric_system root.side)
        (selIndex (Elbow.numeric_system root.side)) (D.tile x.2.1 tr.row) e := by
      rw [(exactAt_selIndex (Elbow.numeric_system root.side) rfl _ e)]
      exact hv
    have forced : e = out := by
      by_contra notOut
      rcases step.other e notOut with occupied | empty
      · apply occupied_excluded T c hc p hp d registered root ph col tr piece free
          (nbr x.1 e) ?_ (by simpa only [odd] using native)
        change _ ∈ (occList tr.row.b final).toFinset ∪
          (((station D tr.row ++ [D.exitMove final (pos 31 1 0) tr.row]).take d.index.val).map
              Prod.fst).toFinset at occupied
        rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                Nat.le_of_lt bound)] at occupied
        simpa only [odd,Elbow.odd_data] using occupied
      · rw [empty] at incoming
        exact Finset.notMem_empty _ incoming
    subst e
    have target : v = ((route D tr.row final)[d.index.val+1]'hi).2 := by
      rw [step.receivers,Entry.tiles] at incoming
      exact Finset.mem_singleton.mp incoming
    refine ⟨out,?_,?_,?_,dir.symm⟩
    · simpa only [physicalMove,Prod.fst,step.position] using native
    · rw [htile,target]
    · rw [hlocal]
      have h := congrArg (Position.translate O) step.position
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Internal source assembly: the numerical contact result is consumed by
all original serial, next-column and reset constructors. The raw endpoint
will discharge this exact tuple from its actual birth contact. -/
theorem node_of_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true)
    (nextStep : let D := (Tile.Construction.Family.Select.oddData root.side).elbow
    let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
    ∃ out : Direction 3,
      let i := d.index.val
      let next := (route D tr.row final)[i+1]'(by
        have len : d.source.moves.length =
            ((Tile.Construction.Family.Select.oddData root.side).elbow.slots tr.row.b
                tr.row.bp).length := by
          rw [piece]
          simp only [SourcePiece.moves,List.length_map,odd,Elbow.odd_data]
        have hi : d.index.val < ((Tile.Construction.Family.Select.oddData root.side).elbow.slots
            tr.row.b tr.row.bp).length :=
          lt_of_lt_of_eq d.index.isLt len
        simpa only [D,i,route,station,List.length_append,List.length_map,List.length_singleton]
          using Nat.add_lt_add_right hi 1)
      (history.placement c).position = (physicalMove root.side (root.phaseFrame ph.val)
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect root.side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (Tile.Construction.Family.Select.oddData root.side).elbow
  let F := root.phaseFrame ph.val
  let O := cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col.val
  let final := decide (col.val+1 = (root.phaseWord ph.val).bits.length)
  have fr : d.frame = F := by simp only [Occurrence.frame,piece,SourcePiece.frame]; rfl
  have before : (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [hs] using (prevOf T c hc p hp).choice_bound
  obtain ⟨out,hpos,htile,hadj,hdir⟩ := nextStep
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [hs] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rw [hdir] at originalBond
  have bound : d.index.val < (station D tr.row).length := by
    have h := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,List.length_map]
        using h
  by_cases next : d.index.val+1 < d.source.moves.length
  · obtain ⟨a,href,hparent,same,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
      intro hit
      simp only [piece,SourcePiece.choiceReached] at hit
      change (((cbpData root.side (root.phaseParity ph.val)).slots tr.row.b tr.row.bp).take
        (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice = true at hit
      change (d.source.choiceReached (d.index.val+1)) = true
      simp only [piece,SourcePiece.choiceReached]
      exact take_choice_mono _ _ _ (by omega) hit)
    have aview := view_at a root ph col tr (same.trans piece) odd
    have hnext : d.index.val+1 < (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
          List.length_map] using next
    have eqNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
    rw [eqNext] at hpos htile hadj
    have av : (a.position,a.tile) = physicalMove root.side F O
        ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index] using aview
    have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) :=
      av.trans (Prod.ext hpos.symm htile.symm)
    have localA : a.localMove.1 = Position.translate O
        ((station D tr.row)[d.index.val+1]'hnext).1 := by
      simp only [Occurrence.localMove,same,piece,SourcePiece.moves,odd,Elbow.odd_data,index,
        station,List.getElem_map]
      rfl
    have pred : a.predecessorLocal = d.localMove.1 := by
      simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
        same,Nat.add_sub_cancel,Occurrence.localMove]
      rfl
    have succ := successor_of_node d a (.serial d a same.symm index chstep) hparent
      (by simp only [Occurrence.frame,same]) pred out (localA ▸ hadj)
      (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
    exact ⟨a,succ,href,hparent,serial_bound d a root ph col tr piece same index chstep c p hp
      href before node,node⟩
  · have last : d.index.val+1 = d.source.moves.length := by have := d.index.isLt; omega
    have lastS : d.index.val+1 = (station D tr.row).length := by
      simpa only [piece,SourcePiece.moves,List.length_map,odd,Elbow.odd_data,station,
          List.length_map] using last
    have exitNext : (route D tr.row final)[d.index.val+1]'(by simp only
                                                                [route,List.length_append,
                                                                List.length_singleton]; omega) =
        D.exitMove final (pos 31 1 0) tr.row := by
      simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
          List.getElem_cons_zero]
    rw [exitNext] at hpos htile hadj
    have fork := station_last_position d root ph col tr piece last
    rw [odd] at fork
    by_cases colLast : col.val+1 = (root.phaseWord ph.val).bits.length
    · have fin : final = true := by simp only [final,colLast,decide_true]
      rw [fin] at hpos htile hadj
      let ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
          (root.phaseStart ph.val) :=
        ⟨col,colLast,tr,root.phaseKey ph.val,last_live root ph col tr colLast⟩
      have choice : d.choice.isSome = true := Tile.Construction.Tower.ChoiceCut.dispatch_last_choice
          d root ph col tr piece last
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpExtra root ph ex rfl,
        ⟨0,by simp only [SourcePiece.moves,CbpExit.extraMoves,List.length_singleton]; omega⟩,
        d.choice,choice⟩
      have aframe : a.frame = F := rfl
      have alocal : a.localMove = (Position.translate O (D.exitMove true (pos 31 1 0) tr.row).1,
          renderSelect root.side true (D.exitMove true (pos 31 1 0) tr.row).2) := by
        simp only [a,Occurrence.localMove,SourcePiece.moves,CbpExit.extraMoves,
            List.getElem_cons_zero,
          ex,odd,Elbow.odd_data,Data.exitMove,ite_true]
        have cell : nbr (pos 31 1 0) yp = Tile.Checker.TreeStock.pos 31 2 0 := by decide
        rw [cell]
        rfl
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,alocal]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex,odd]
        rfl
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpReset root ph ex rfl) last rfl (by
          simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (by rw [alocal]; exact hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,inherited_bound d a root ph ex rfl piece rfl rfl c p hp rfl before,node⟩
    · have nextCol : col.val+1 < (root.phaseWord ph.val).bits.length := by have := col.isLt; omega
      let col' : Fin (root.phaseWord ph.val).bits.length := ⟨col.val+1,nextCol⟩
      let tr' := Tile.Construction.Transport.TrunkTraces.phaseTrace root ph col'
      have control : tr'.state = tr.row.t := by
        rw [Tile.Construction.Align.PaceDeterminism.column_row root ph col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).1
      have written : tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
        rw [phase_prefix root ph col tr,Tile.Construction.Align.PaceDeterminism.column_row root ph
            col tr]
        exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root ph col col' rfl).2
      let a : Occurrence := ⟨.birth (history.rank c),d.ref,.cbpStation root ph col' tr',
        ⟨0,by
          have hh := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good root.side
              (root.phaseParity ph.val)).head tr'.row.b tr'.row.bp
          obtain ⟨x,hx,_,_⟩ := hh
          have : 0 < ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).length :=
            List.length_pos_of_mem (List.mem_of_mem_head? hx)
          simpa only [SourcePiece.moves,List.length_map] using this⟩,
        none,by
          change false = (((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).take 1).any _
          have hh : ((cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b
              tr'.row.bp).head? =
              some (pos (-1) 1 1,(cbpData root.side (root.phaseParity ph.val)).luKind,
                  Mode.plain) := by
            simpa only [odd,Elbow.odd_data] using (Elbow.head root.side tr'.row.b tr'.row.bp)
          cases hx : (cbpData root.side (root.phaseParity ph.val)).slots tr'.row.b tr'.row.bp with
          | nil => simp [hx] at hh
          | cons x xs =>
            simp only [hx,List.head?_cons,Option.some.injEq] at hh
            rw [hh]
            rfl⟩
      have fin : final = false := by simp only [final,colLast,decide_false]
      rw [fin] at hpos htile hadj
      have aframe : a.frame = F := rfl
      have headAt := Elbow.head root.side tr'.row.b tr'.row.bp
      rw [List.head?_eq_getElem?] at headAt
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1),
          renderSelect root.side true (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,Occurrence.localMove,SourcePiece.moves,odd,Elbow.odd_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,SourcePiece.moves,List.length_map,odd,Elbow.odd_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) := by
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans headAt)
        rw [hx]
        rw [Elbow.tile_lu root.side tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin root.side true (root.phaseWord ph.val).bits.length col'.val)
              (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side true _ col'.val
            col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val root.side true _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change a.frame.place a.localMove.1 = _
          rw [aframe,localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,odd]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell root.side true _ col.val
            nextCol).symm
      have graph : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph d a :=
        .join d a (by rw [piece]; exact .cbpNext root ph col col' tr tr' rfl control written) last
            rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice,
            piece,a])
      have succ := successor_of_node d a graph rfl (aframe.trans fr.symm) pred out
        (localPos ▸ hadj) (by
        have tileNode : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [tileNode]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,dispatch_none_bound a c rfl rfl,node⟩

/-- The complete original odd source and choice successor. -/
theorem odd_cbp_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.dispatch a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  exact node_of_next T c hc p hp hpar d hs root ph col tr piece odd
    (actual_next T c hc p hp hpar d hs root ph col tr piece odd)

theorem raw_odd_cbp_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) (odd : root.phaseParity ph.val = true) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨a,succ,href,parent,bound,node⟩ :=
    odd_cbp_station_node T c hc p hp hpar d hs root ph col tr piece odd
  have before := (prevOf T c hc p hp).choice_bound
  rw [hs] at before
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.dispatch a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans before.1
  · rw [hs]
    exact AuthSourceEdge.dispatch d a succ
  · intro d' eq
    cases eq
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc p hp d a hs succ

/-- Complete original dispatch CBP station admission, with parity split internally. -/
theorem raw_cbp_station_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr) :
    Admitted raw c (prevOf T c hc) := by
  cases parity : root.phaseParity ph.val with
  | false => exact Tile.Construction.Head.EvenCbpRegistration.raw_even_cbp_station_admitted raw T c
              hc p hp hpar d hs root ph col tr piece parity
  | true => exact raw_odd_cbp_station_admitted raw T c hc p hp hpar d hs root ph col tr piece parity

end

end Tile.Construction.Odd.CbpRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.CbpRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Select.Select.Data (occList) in
open Tile.Construction.Head.EvenCbpRegistration (station route) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (col : Fin (root.phaseWord ph.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity ph.val) (root.phaseStart ph.val)
      (root.phaseWord ph.val).bits col)
    (piece : d.source = .cbpStation root ph col tr),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Odd.CbpRegistration.raw_cbp_station_admitted_proof
end
