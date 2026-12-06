-- Prove2me | solution 1 for Tile.Construction.Select.StationRegistration.raw_select_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T22:34:02.82434+00:00
-- url     : https://prove2.me/submissions/1f169ce3-d42a-432b-8748-d46b6f948d69

import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_c6.hex_e7.Def_Tile_Construction_Select_TraceTable
import Definitions.hex_26.hex_cb.Def_Tile_Construction_Tower_ChoiceCut
import Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
import Theorems.hex_f3.hex_ed.Thm_Tile_Construction_Tower_SelectInput_select_station_encodes
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_bd.hex_68.Thm_Tile_Construction_Orientation_SelectFibre_slot_star_fibre
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_10.hex_87.Def_Tile_Construction_Select_GuideOccupied
import Theorems.hex_da.hex_d1.Thm_Tile_Construction_Select_ShapeIdx_recv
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
import Init.Core
import Init.Data.List.Basic
import Init.Prelude
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Aesop.Search.Queue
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.List.Nodup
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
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

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

/-- The agreement is symmetric. -/
theorem symm (h : TablesAgree R D E) : TablesAgree R E D where
  zero := h.zero
  opts := fun s hs b => (h.opts s hs b).symm
  targets := fun s hs b o ho => h.targets s hs b o (by rw [h.opts s hs b]; exact ho)
  keys := h.keys.symm
  live := h.live.symm

/-- A row of `D` from a state outside `R` is a row of `E`, and leads outside `R`. -/
theorem row_transfer (h : TablesAgree R D E) (hn : D.n = E.n) {r : Row} (hr : r ∈ D.rows)
    (hR : R.contains r.s = false) : r ∈ E.rows ∧ R.contains r.t = false := by
  obtain ⟨hlt, hmem⟩ := (D.mem_rows r).1 hr
  refine ⟨(E.mem_rows r).2 ⟨by rw [← hn]; exact hlt, ?_⟩, h.targets r.s hR r.b _ hmem⟩
  rw [← h.opts r.s hR r.b]
  exact hmem

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.DiffStates
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

theorem newByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ newByCode code f xs ys → x ∈ xs
  | 0, _, _, _, h => by simp [newByCode] at h
  | _ + 1, [], _, _, h => by simp [newByCode] at h
  | _ + 1, _ :: _, [], _, h => by simpa only [newByCode] using h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [newByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (newByCode_sub f as (b :: bs) h)
      · exact List.mem_cons_of_mem _ (newByCode_sub f as bs h)
      · exact newByCode_sub f (a :: as) bs h

theorem mergeByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ mergeByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [mergeByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [mergeByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [mergeByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [mergeByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ unionByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [unionByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [unionByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [unionByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [unionByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as bs h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionPass_sub : ∀ (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ (unionPass code runs).flatten → x ∈ runs.flatten
  | [], _, h => by simp [unionPass] at h
  | [_], _, h => by simpa only [unionPass] using h
  | xs :: ys :: rest, x, h => by
      simp only [unionPass, List.flatten_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases unionByCode_sub code _ xs ys h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (unionPass_sub rest h))

theorem unionRuns_sub : ∀ (n : ℕ) (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ unionRuns code n runs → x ∈ runs.flatten
  | 0, _, _, h => by simpa only [unionRuns] using h
  | _ + 1, [], _, h => by simp [unionRuns] at h
  | _ + 1, [_], _, h => by simpa only [unionRuns, List.flatten_cons, List.flatten_nil,
      List.append_nil] using h
  | n + 1, xs :: ys :: rest, _, h => by
      simp only [unionRuns] at h
      exact unionPass_sub code _ (unionRuns_sub n _ h)

theorem sortByCode_sub (l : List (σ × ℕ)) {x : σ × ℕ} (h : x ∈ sortByCode code l) :
    x ∈ l := by
  have h' := unionRuns_sub code _ _ h
  simp only [List.mem_flatten, List.mem_map] at h'
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := h'
  rw [List.mem_singleton] at hx
  rw [hx]
  exact hy

/-- **Every pair the search returns satisfies an invariant** that holds on its first layer and
passes to successors. -/
theorem reachCodes_all (P : σ × ℕ → Prop) (succ : σ × ℕ → List (σ × ℕ))
    (hP : ∀ x, P x → ∀ y ∈ succ x, P y) :
    ∀ (f : ℕ) (seen frontier : List (σ × ℕ)), (∀ x ∈ seen, P x) →
      (∀ x ∈ frontier, P x) → ∀ x ∈ reachCodes code succ f seen frontier, P x
  | 0, seen, _, hs, _, x, hx => by
      simp only [reachCodes] at hx
      exact hs x hx
  | f + 1, seen, frontier, hs, hf, x, hx => by
      have hnew : ∀ y ∈ newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen,
          P y := by
        intro y hy
        have hy' := sortByCode_sub code _ (newByCode_sub code _ _ _ hy)
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy'
        exact hP z (hf z hz) y hyz
      have hseen : ∀ y ∈ mergeByCode code listFuel seen
          (newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen), P y := by
        intro y hy
        rcases mergeByCode_sub code _ _ _ hy with hy | hy
        · exact hs y hy
        · exact hnew y hy
      simp only [reachCodes] at hx
      split_ifs at hx
      · exact hs x hx
      · exact reachCodes_all P succ hP f _ _ hseen hnew x hx
      · exact hseen x hx

end Reach

section Out

variable {R : List ℕ} {D E : Data}

theorem map_some_inv {α β : Type} {f : α → β} :
    ∀ {o : Option α} {y : β}, o.map f = some y → ∃ r, f r = y
  | some r, _, h => ⟨r, Option.some.inj h⟩
  | none, _, h => by simp at h

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The SELECT code table stays outside `R`** when its header state does. -/
theorem selReach_out (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D)
    (K : KeyCode (Ph × (Bool × Bool × Bool × Bool))) {start : ℕ}
    (hs : R.contains start = false) :
    ∀ x ∈ selReach alpha D K start, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [((ph0, (false, false, false, false)), (D.pick start true false).2)],
      R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [selSucc, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨s, -, a, -, hy⟩ := hy
  split at hy
  · cases hy
  · obtain ⟨r, rfl⟩ := map_some_inv hy
    exact treeScan_out h hT _ _ hx

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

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

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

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

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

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

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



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

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem evenData_extras : ∀ i : Fin 4, (evenData i).extras = BF.data.extras
  | 0 => rfl
  | 1 => BF1e.extras_eq
  | 2 => BF2e.extras_eq
  | 3 => BF3e.extras_eq

end Tile.Construction.Family.Select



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

-- source: Tile.Construction.Select.BF1eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT codes lie outside `diffStates`: the search starts at `selStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`selReach_out`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := selReach_out _ tables_agree BF.treeOK _ (by decide) y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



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

-- source: Tile.Construction.Select.BF3eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check: same codes, same states). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  BF1e.sel_out

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF2eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.sel_out

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- **Every option path ends in the state set.** -/
theorem optPath_mem (D : Data) (h : TreeOK D) {s : ℕ} {bs : List Bool} {t : ℕ}
    (hp : OptPath D s bs t) : ∀ S : List ℕ, s ∈ S → t ∈ runSet (recTree D) S bs := by
  induction hp with
  | nil s => intro S hS; exact hS
  | cons s b bs t r hr hs hb hk _ ih =>
    intro S hS
    apply ih
    obtain ⟨o, ho, ht⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    unfold stepSet
    refine List.mem_flatMap.mpr ⟨s, hS, ?_⟩
    rw [keyT_eq D h, if_pos hk, optsT_eq D h]
    rw [hs, hb] at ho
    exact List.mem_map.mpr ⟨o, ho, ht.symm⟩

theorem isCode_spec {selCode : SelCode} {p : Ph} {c : ℕ} (h : isCode selCode p c = true) :
    ∃ y ∈ selCode, y.1.1 = p ∧ y.2 = c := by
  unfold isCode at h
  obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨y, hy, hc⟩

/-- **The check gives the trace fact.** -/
theorem traceFact_of_check (D : Data) (h : TreeOK D) (selStart : ℕ) (selCode : SelCode)
    (hc : traceCheck (recTree D) selStart selCode = true) : TraceFact D selStart selCode := by
  unfold traceCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hh, hcodes⟩, hscan⟩, hfin⟩, hstart⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact isCode_spec (hh t (optPath_mem D h ht [selStart] (List.mem_singleton_self _)))
  · intro x hx
    rw [← keyT_eq D h]
    exact hcodes x hx
  · intro x hx s hs hbad k t hk ht
    have h1 := hscan x hx s hs
    unfold scanOK at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq, hbad, false_or, List.all_eq_true,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have h2 := h1 k (by omega) t (optPath_mem D h ht [x.2] (List.mem_singleton_self _))
    obtain ⟨h3, h4⟩ := h2
    refine ⟨fun hk1 => ?_, fun hkl => ?_⟩
    · rw [← keyT_eq D h]
      rcases h3 with h3 | h3
      · omega
      · exact h3
    · rcases h4 with h4 | h4
      · exact absurd hkl h4
      · exact isCode_spec h4
  · intro x hx k t hk1 hk ht
    have h1 := hfin x hx
    unfold finalOK at h1
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 k hk with h2 | h2
    · omega
    · rw [← keyT_eq D h]
      exact h2 t (optPath_mem D h ht [x.2] (List.mem_singleton_self _))
  · rw [← keyT_eq D h]
    exact hstart

/-- **An option path of `D` from outside `R` is an option path of `E`**, and ends outside `R`. -/
theorem optPath_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E) (hn : D.n = E.n)
    {s : ℕ} {bs : List Bool} {t : ℕ} (hp : OptPath D s bs t) :
    R.contains s = false → OptPath E s bs t ∧ R.contains t = false := by
  induction hp with
  | nil s => exact fun hs => ⟨OptPath.nil s, hs⟩
  | cons s b bs t r hr hs hb hk _ ih =>
    intro hR
    have hR' : R.contains r.s = false := by rw [hs]; exact hR
    obtain ⟨hrE, ht⟩ := h.row_transfer hn hr hR'
    obtain ⟨hp', htR⟩ := ih ht
    exact ⟨OptPath.cons s b bs t r hrE hs hb (by rw [← h.keyOf_eq]; exact hk) hp', htR⟩

/-- **The trace fact moves to a table that agrees outside `R`**, when the codes and the
start lie outside `R`. -/
theorem TraceFact.transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E) (hn : D.n = E.n)
    {selStart : ℕ} {selCode : SelCode} (hc : selCode.all (fun x => !R.contains x.2) = true)
    (hs : R.contains selStart = false) (hD : TraceFact D selStart selCode) :
    TraceFact E selStart selCode where
  header t hp := hD.header t (optPath_transfer h.symm hn.symm hp hs).1
  codes x hx := by
    rw [← h.keyOf_eq]
    exact hD.codes x hx
  scan x hx s hs' hph k t hk hp := by
    obtain ⟨h1, h2⟩ := hD.scan x hx s hs' hph k t hk
      (optPath_transfer h.symm hn.symm hp (Data.out_of_all hc hx)).1
    exact ⟨fun hk1 => by rw [← h.keyOf_eq]; exact h1 hk1, h2⟩
  final x hx k t hk1 hk2 hp := by
    rw [← h.keyOf_eq]
    exact hD.final x hx k t hk1 hk2 (optPath_transfer h.symm hn.symm hp (Data.out_of_all hc hx)).1
  start := by
    rw [← h.keyOf_eq]
    exact hD.start

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem check_BF : traceCheck (recTree BF.data) BF.selStart (codeOf BF.selCode) = true := by
  decide +kernel

theorem trace_BF : TraceFact BF.data BF.selStart (codeOf BF.selCode) :=
  traceFact_of_check _ treeOK_BF _ _ check_BF

/-- The side-`1` trace fact: the `BF` trace fact, transferred (`BF1e.tables_agree`; the
SELECT codes and start lie outside `BF1e.diffStates`). -/
theorem trace_BF1e : TraceFact BF1e.data BF1e.selStart (codeOf BF1e.selCode) :=
  TraceFact.transfer BF1e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF1e.data.n = 2904 from rfl).symm)
    BF1e.sel_out (by decide) trace_BF

/-- The side-`2` trace fact: the `BF` trace fact, transferred (`BF2e.tables_agree`; the
SELECT codes and start lie outside `BF2e.diffStates`). -/
theorem trace_BF2e : TraceFact BF2e.data BF2e.selStart (codeOf BF2e.selCode) :=
  TraceFact.transfer BF2e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF2e.data.n = 2904 from rfl).symm)
    BF2e.sel_out (by decide) trace_BF

/-- The side-`3` trace fact: the `BF` trace fact, transferred (`BF3e.tables_agree`; the
SELECT codes and start lie outside `BF3e.diffStates`). -/
theorem trace_BF3e : TraceFact BF3e.data BF3e.selStart (codeOf BF3e.selCode) :=
  TraceFact.transfer BF3e.tables_agree
    ((show BF.data.n = 2904 from rfl).trans (show BF3e.data.n = 2904 from rfl).symm)
    BF3e.sel_out (by decide) trace_BF

end Tile.Construction.Select.TraceTable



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

open Tile.Geometry.Segments (axisSegment polyFrom)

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

theorem even_station_length (b bp : Bool) :
    (polyline (stationCorners false b bp)).length = if b then 124 else 128 := by
  cases b <;> cases bp <;> decide +kernel

/-- **An even shape has `128` slots reading `0`, `124` reading `1`.** -/
theorem even_length (b bp : Bool) : (BF.data.slots b bp).length = if b then 124 else 128 := by
  have h := congrArg List.length (even_points b bp)
  rw [List.length_map] at h
  rw [h]
  exact even_station_length b bp

end Tile.Construction.Select.SlotGeometry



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

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

end Occurrence

/-- Exact source coverage: all actual station occurrences, plus the actual
extras. This does not remove the extras or replace them with a closure premise. -/
theorem stock_coverage (D : Data) (v : PTile) :
    v ∈ D.stock ↔ (∃ o : Occurrence D, v = o.sourceTile) ∨ v ∈ D.extras := by
  constructor
  · intro hv
    rcases (D.mem_stock v).mp hv with ⟨r, hr, x, hx, hvx⟩ | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact Or.inl ⟨⟨r, hr, j, x, hj⟩, hvx⟩
    · exact Or.inr he
  · rintro (⟨o, rfl⟩ | he)
    · exact o.source_mem
    · exact (D.mem_stock v).mpr (Or.inr he)

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Select.BondGraph
section

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)

open Tile.Construction.Native.SelectClassifier (installedData)

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- The length is that of the station polyline
(`Tile.Construction.Select.SlotGeometry.even_length`). -/
theorem shape_length (i : Fin 4) (b bp : Bool) :
    ((installedData i false).slots b bp).length = shapeLen b := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_length b bp

/-- The last slot: `(31,1,0)`, class `37` with value `key` on `+y`, class `5` with value `t`
on `+z`. -/
theorem last_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[shapeLen b - 1]?).map
        (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) =
      some (pos 31 1 0, some (37, [Sel.key]), some (5, [Sel.t])) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Select.BondGraph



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

/-- Four data constructors, without reducing any option list or source stock. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false := by
  fin_cases k <;> rfl

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

theorem extraAll_eq (i : Fin 4) : extraAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : extraAll (Tile.Construction.Family.Select.evenData i) =
      extraAll Tile.Construction.Select.Select.BF.data := by
    unfold extraAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

theorem launchAll_eq (i : Fin 4) : launchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h : launchAll (Tile.Construction.Family.Select.evenData i) =
      launchAll Tile.Construction.Select.Select.BF.data := by
    unfold launchAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes mem_shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- No extra receives a non-boundary glued face. -/
theorem recv_extra (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    (t : PTile) (ht : t ∈ (Tile.Construction.Family.Select.evenData i).extras) :
    (t f.opposite).map (fun x => canon x.1) ≠ some (canon c) := by
  have h := Tile.Construction.Select.ShapeFacts.extraAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.extraAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or, List.all_eq_true] at h3
  simpa using h3 t ht

theorem no_ym37 (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z) : cls z.2.1 ym ≠
        some 37 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h1
  exact h1.2

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem optPath_append {D : Data} :
    ∀ (l₁ l₂ : List Bool) (s t : ℕ), OptPath D s (l₁ ++ l₂) t →
      ∃ u, OptPath D s l₁ u ∧ OptPath D u l₂ t
  | [], _, s, _, h => ⟨s, OptPath.nil s, h⟩
  | b :: bs, l₂, s, t, h => by
    cases h with
    | cons _ _ _ _ r hr hs hb hk h' =>
      obtain ⟨u, h1, h2⟩ := optPath_append bs l₂ r.t t h'
      exact ⟨u, OptPath.cons s b bs u r hr hs hb hk h1, h2⟩

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

theorem optPath_nil_eq {D : Data} {s t : ℕ} (h : OptPath D s [] t) : t = s := by
  cases h; rfl

variable {T : BFSelectTable}

/-- **The body trace**: from a code, along a grammatical body followed by `E`, an option path
reaches a live state only at the very end. -/
theorem trace_body (hT : SelTraceFact T) :
    ∀ (u : List Sym) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ), x ∈ T.selCode →
      (∀ s ∈ u, s ∈ selAlphabetF) → PhRun x.1.1 u →
      ∀ (l : List Bool) (t : ℕ), l <+: (u ++ [Sym.E]).flatMap encF →
        OptPath T.base.data x.2 l t → T.base.data.keyOf t < 4 →
          l = (u ++ [Sym.E]).flatMap encF := by
  intro u
  induction u with
  | nil =>
    intro x hx _ _ l t hl hp hlive
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hl ⊢
    have hl' := List.prefix_iff_eq_take.mp hl
    have hlen : l.length ≤ (encF Sym.E).length := hl.length_le
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · exfalso
      rw [List.length_eq_zero_iff.mp h0] at hp
      have := optPath_nil_eq hp
      subst this
      have := hT.codes x hx
      omega
    · by_cases hlt : l.length < (encF Sym.E).length
      · exfalso
        rw [hl'] at hp
        have := hT.final x hx l.length t h0 hlt hp
        omega
      · rw [hl', List.take_of_length_le (by omega)]
  | cons s u ih =>
    intro x hx hu hph l t hl hp hlive
    have hs : s ∈ selAlphabetF := hu s (by simp)
    have hph1 : phStep x.1.1 s ≠ phBad := hph.1
    rw [List.cons_append, List.flatMap_cons] at hl ⊢
    rcases prefix_append_cases hl with ⟨k, hk, rfl⟩ | ⟨l', rfl, hl'⟩
    · exfalso
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have := optPath_nil_eq hp
        subst this
        have := hT.codes x hx
        omega
      · have := (hT.scan x hx s hs hph1 k t hk hp).1 h0
        omega
    · obtain ⟨u0, h1, h2⟩ := optPath_append _ _ _ _ hp
      have hfull : (encF s).take (encF s).length = encF s := List.take_length
      obtain ⟨y, hy, hyp, hyt⟩ :=
        (hT.scan x hx s hs hph1 (encF s).length u0 le_rfl (by rw [hfull]; exact h1)).2 rfl
      have hrest := ih y hy (fun s' hs' => hu s' (by simp [hs'])) (by rw [hyp]; exact hph.2)
        l' t hl' (by rw [hyt]; exact h2) hlive
      rw [hrest]

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

theorem tab_start (i : Fin 4) : (Tile.Construction.Labels.SelExhaustion.tab i).selStart = 3 := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- Erasure retains the existing all-options input path. -/
theorem OutputPath.erase {D : Data} {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : Tile.Construction.Select.WordTrace.OptPath D s input t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out t r hr hs hb hk h ih => exact .cons s b bs t r hr hs hb hk ih

theorem OutputPath.append {D : Data} {s u t : Nat} {i₁ i₂ o₁ o₂ : List Bool}
    (h₁ : OutputPath D s i₁ o₁ u) (h₂ : OutputPath D u i₂ o₂ t) :
    OutputPath D s (i₁ ++ i₂) (o₁ ++ o₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.TraceProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceProved

open Tile.Construction.Select.Select

/-- The two `OptPath`s agree. -/
theorem optPath_conv {D : Data} {s : ℕ} {bs : List Bool} {t : ℕ}
    (h : Tile.Construction.Select.WordTrace.OptPath D s bs t) :
        Tile.Construction.Select.TraceTable.OptPath D s bs t := by
  induction h with
  | nil s => exact Tile.Construction.Select.TraceTable.OptPath.nil s
  | cons s b bs t r hr hs hb hk _ ih => exact Tile.Construction.Select.TraceTable.OptPath.cons s b
                                          bs t r hr hs hb hk ih

/-- `SelTraceFact T` from the parametric trace fact of its data. -/
theorem selTraceFact_of {T : BFSelectTable}
    (h : Tile.Construction.Select.TraceTable.TraceFact T.base.data T.selStart T.selCode) :
    Tile.Construction.Select.WordTrace.SelTraceFact T :=
  ⟨fun t ht => h.header t (optPath_conv ht), h.codes,
    fun x hx s hs hb k t hk ht => h.scan x hx s hs hb k t hk (optPath_conv ht),
    fun x hx k t h1 h2 ht => h.final x hx k t h1 h2 (optPath_conv ht), h.start⟩

/-- **`SelTraceFact` for the four even tables.** -/
theorem selTraceFact_tab (k : Fin 4) : Tile.Construction.Select.WordTrace.SelTraceFact
    (Tile.Construction.Labels.SelExhaustion.tab k) :=
  match k with
  | 0 => selTraceFact_of Tile.Construction.Select.TraceTable.trace_BF
  | 1 => selTraceFact_of Tile.Construction.Select.TraceTable.trace_BF1e
  | 2 => selTraceFact_of Tile.Construction.Select.TraceTable.trace_BF2e
  | 3 => selTraceFact_of Tile.Construction.Select.TraceTable.trace_BF3e

end Tile.Construction.Select.TraceProved



end

-- source: Tile.Construction.Orientation.SelectSourceContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSourceContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Orientation.SelectOccurrence Tile.Construction.Orientation.SelectInput

open Tile.Construction.Select.ShapeFacts (boundary cls)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A rendered symbolic face retains its canonical source class. -/
theorem class_of_tile_face (D : Data) (kind : Kind) (r : Row)
    (e : Direction 3) (l : Label) (h : D.tile kind r e = some l) :
    cls kind e = some (Tile.Construction.Select.Fibres.canon l.1) := by
  change (kind.face e).map _ = some l at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  rw [cls, hg]
  exact congrArg (fun L : Label => some (Tile.Construction.Select.Fibres.canon L.1)) he

/-- Reindex the actual source lookup at the existing shape theorem's data. -/
theorem even_slot_at {k : Fin 4} (o : EvenOccurrence k) :
    ((Tile.Construction.Family.Select.evenData k).slots o.row.b o.row.bp)[o.index]? =
        some o.slot := by
  rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
  exact o.slot_at

/-- Exact actual label on the last source slot's head exit. -/
theorem last_yp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile yp = some (37, [(tab k).base.data.keyOf o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fyp = some (37, [Sel.key]) :=
    congrArg (fun p => p.2.1) (Option.some.inj hh)
  change o.slot.2.1.fyp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

end Tile.Construction.Orientation.SelectSourceContact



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

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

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

theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

end

end Tile.Construction.Select.Input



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

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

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

theorem select_last_choiceReached (role : SelectStationRole)
    (last : role.slot.val+1 =
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).length) :
    role.choiceReached = true := by
  exact last_cut_choice _ _ last
    (cbp_slots_any_choice role.side role.odd role.trace.row.b role.trace.row.bp)

theorem select_last_choice_some
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {finish : (simulator code hcode hseed).State}
    (role : SelectStationRole) (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (choice : Option EntryRef)
    (last : role.slot.val+1 =
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).length)
    (bound : role.ChoiceBinding history child choice) :
    ∃ ref, choice = some ref := by
  have cut := select_last_choiceReached role last
  cases choice with
  | none =>
      change role.choiceReached = false at bound
      rw [cut] at bound
      cases bound
  | some ref => exact ⟨ref,rfl⟩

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

-- source: Tile.Construction.Select.EdgeRebase
section

set_option autoImplicit false

namespace Tile.Construction.Select.EdgeRebase

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

/-- Restricting a longer mapped prefix recovers the same shorter prefix. -/
theorem mapped_take_prefix {α β : Type*} (xs : List α) (evaluate : α → β)
    (i j : Nat) (order : i ≤ j) :
    (xs.take i).map evaluate = ((xs.take j).map evaluate).take i := by
  rw [← List.map_take,List.take_take,Nat.min_eq_left order]

/-- One row's serial child extends its complete positioned six-face prefix
. No installed slot, control row, or spelling table is evaluated. -/
theorem serial_sourcePrefix (shown child : SelectStationRole)
    (word : shown.word = child.word) (side : shown.side = child.side)
    (odd : shown.odd = child.odd) (frame : shown.frame = child.frame)
    (column : shown.column.val = child.column.val)
    (row : shown.trace.row = child.trace.row)
    (next : child.slot.val = shown.slot.val+1) :
    shown.sourcePrefix = child.sourcePrefix.take (shown.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix
  simp only [word,side,odd,frame,column,row]
  exact mapped_take_prefix _ _ (shown.slot.val+1) (child.slot.val+1) (by omega)

end Tile.Construction.Select.EdgeRebase



end

-- source: Tile.Construction.Orientation.SelectContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Labels.SelExhaustion Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.SelectOccurrence

open Tile.Construction.Orientation.SelectSourceContact Tile.Construction.Orientation.SelectFibre

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The exact source incoming set provides a stock witness and a matching
source face. The already proved source-index exactness is used symbolically. -/
theorem source_incoming_faces (k : Fin 4) (t v : PTile) (d : Direction 3)
    (l : Label) (ht : t d = some l)
    (hv : v ∈ incomingTiles (srcSys (tab k)) t d) :
    v ∈ (tab k).base.data.stock ∧ v d.opposite = some l := by
  have hi : v ∈ indexedIncoming (srcSys (tab k)) (selIndex (srcSys (tab k))) t d := by
    rw [exactAt_selIndex (srcSys (tab k)) rfl t d]
    exact hv
  exact (mem_indexedIncoming (srcSys (tab k)) rfl t d l ht v).mp hi

end Tile.Construction.Orientation.SelectContact



end

-- source: Tile.Construction.Orientation.SelectExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- Projection of the literal extras constructor of each installed frame.
No row, shape, physical stock or generated catalogue is evaluated. -/
theorem extras_eq (k : Fin 4) :
    (tab k).base.data.extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, Tile.Construction.Select.Select.mk]

theorem source_input (key : Key) : sourceHead key ym = some (37, [keyCode key]) := rfl

/-- Every nonblank actual extra is one of the four semantic heads. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

end Tile.Construction.Orientation.SelectExtras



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

-- source: Tile.Construction.Select.GuideOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Select.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- **Station ancestry.** -/
theorem station_anc (T : Tower raw n) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < n), history.rank a = k →
      ∀ (R : SelectStationRole) (ch : Option EntryRef), (T.1 a ha).source = .selectStation R ch →
      ∀ j, j < R.column.val → LastReg T R.word R.side R.odd R.frame j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk R ch hs j hj
  rcases back T a ha with ⟨x, -, hinit⟩ | ⟨p, hp, he⟩
  · rw [hs] at hinit
    exact (hinit : False).elim
  · rw [hs] at he
    generalize hps : (T.1 p (lt_trans hp ha)).source = ps at he
    cases he with
    | receiverSelect context index _ last word side parity frame column first =>
      omega
    | selectStation before _ oldChoice _ edge choice =>
      cases edge with
      | serial word side odd frame column row control written next =>
        have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j (by omega)
        rw [word, side, odd, frame] at this
        exact this
      | pending refinement next =>
        obtain ⟨word, side, odd, frame, column, -⟩ := refinement
        have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j (by omega)
        rw [word, side, odd, frame] at this
        exact this
      | nextColumn word side odd frame last first column control written =>
        rw [column] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have := ih (history.rank p) (hk ▸ hp) p _ rfl before oldChoice hps j hlt
          rw [word, side, odd, frame] at this
          exact this
        · refine ⟨before, oldChoice, ⟨p, _, hps⟩, word, side, odd, frame, heq.symm, ?_⟩
          exact last

end

end Tile.Construction.Select.GuideOccupied



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

open Classical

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
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

variable (T : Tower raw n)

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

end Prefix

end

end Tile.Construction.Tower.Ancestry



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

-- source: Tile.Construction.Head.EvenCbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenCbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList driver carried_union_parent)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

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

end

end Tile.Construction.Head.EvenCbpRegistration



end

-- source: Tile.Construction.Head.EvenOutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenOutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (geomB readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station route frame_nbr frame_direction contact_numeric)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory Tile.Construction.Passes.Delay.DepositRepairStock.E Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator Tile.Construction.Platform.Construction.codeData

/-- The original reference geometry rules out a station cell at the reset
head position. This uses the existing generic slab property. -/
theorem slot_geometry (side : Fin 4) (b bp : Bool) (x : Slot)
    (hx : x ∈ (tab side).base.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧
      (x.1 0 = 31 → x.1 = pos 31 1 0 ∨ 6 ≤ x.1 2) := by
  have h := List.all_eq_true.mp ((tab side).base.wf.geometry b bp) x hx
  simp only [geomB,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not] at h
  tauto

/-- An actual positive numeric receiver at the reset cell is the literal
last-fork head; arbitrary numeric states and all source ordinals remain. -/
theorem reset_receiver (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]? = some x)
    (e : Direction 3) (label : Label)
    (face : (tab side).base.data.tile x.2.1 r e = some label)
    (v : PTile) (incoming : v ∈ incomingTiles (srcSys (tab side))
      ((tab side).base.data.tile x.2.1 r) e)
    (atReset : nbr x.1 e = pos 31 2 0) :
    j+1 = ((tab side).base.data.slots r.b r.bp).length ∧ e = yp ∧
      ∃ key : Tile.Construction.Family.SelectKeyedRoute.Key,
        (tab side).base.data.keyOf r.t = Tile.Construction.Orientation.SelectExtras.keyCode key ∧
        v = Tile.Construction.Orientation.SelectExtras.sourceHead key := by
  have gx := slot_geometry side r.b r.bp x (List.mem_of_getElem? hx)
  have coords := congrArg (fun q : Position 3 => (q 0,q 1,q 2)) atReset
  have dirs : e = xp ∨ e = yp := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exact Or.inl rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exact Or.inr rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
  obtain ⟨vstock,vface⟩ := Tile.Construction.Orientation.SelectContact.source_incoming_faces
    side _ v e label face incoming
  rcases dirs with rfl | rfl
  · exfalso
    change (x.2.1.face xp).map _ = some label at face
    obtain ⟨⟨c,A⟩,rawFace,spell⟩ := Option.map_eq_some_iff.mp face
    have clsEq : label.1 = c := congrArg Prod.fst spell.symm
    have src : ((Tile.Construction.Family.Select.evenData side).slots r.b r.bp)[j]? = some x := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
      exact hx
    have nonboundary : Tile.Construction.Select.ShapeFacts.boundary r.b j xp = false := by
      simp [Tile.Construction.Select.ShapeFacts.boundary,xp,ym,yp,zm,zp]
    rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage _ v).mp vstock with
      ⟨z,rfl⟩ | extra
    · have zclass := Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
        _ z.slot.2.1 z.row xp.opposite label vface
      rw [clsEq] at zclass
      have zslot : ((Tile.Construction.Family.Select.evenData side).slots z.row.b z.row.bp)[z.index]? =
          some z.slot := by
        rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
        exact z.slot_at
      have posEq := (Tile.Construction.Select.ShapeIdx.recv side src rawFace nonboundary zslot zclass).1
      have gz := slot_geometry side z.row.b z.row.bp z.slot z.slot_mem
      rw [posEq,atReset] at gz
      simp [pos] at gz
    · have extra' : v ∈ (Tile.Construction.Family.Select.evenData side).extras := by
        rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
        exact extra
      have no := Tile.Construction.Select.ShapeIdx.recv_extra side src rawFace nonboundary v extra'
      apply no
      rw [vface]
      simp only [Option.map_some,clsEq]
  · have xp : x.1 = pos 31 1 0 := by
      funext axis
      have c := congrFun atReset axis
      fin_cases axis <;> simp [nbr,Position.translate,Direction.step,pos,yp,
        AxisSign.coefficient,Pi.single_apply] at c ⊢ <;> omega
    let xs := (tab side).base.data.slots r.b r.bp
    have bound : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    have lastpos := (tab side).base.wf.last r.b r.bp
    change (xs.getLast?).map Prod.fst = some (pos 31 1 0) at lastpos
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at lastpos
    have nodup : (xs.map Prod.fst).Nodup := by
      exact (List.nodup_append.mp ((tab side).base.wf.nodup r.b r.bp false)).1
    have current : (xs[j]'bound).1 = pos 31 1 0 := by
      have eq := Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hx)
      exact (congrArg (fun z : Slot => z.1) eq).trans xp
    have index : j = xs.length-1 := by
      apply (List.Nodup.getElem_inj_iff nodup
        (hi := by simpa using bound) (hj := by simp only [List.length_map]; omega)).mp
      simpa only [List.getElem_map] using current.trans (Option.some.inj lastpos).symm
    have last : j+1 = xs.length := by omega
    let o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence side := ⟨r,hr,j,x,hx⟩
    have len : xs.length = Tile.Construction.Select.BondGraph.shapeLen r.b := by
      have h := Tile.Construction.Select.BondGraph.shape_length side r.b r.bp
      change ((Tile.Construction.Family.Select.evenData side).slots r.b r.bp).length = _ at h
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side] at h
      exact h
    have exactFace := Tile.Construction.Orientation.SelectSourceContact.last_yp o (by
      change j = Tile.Construction.Select.BondGraph.shapeLen r.b-1
      omega)
    have val : label = (37,[(tab side).base.data.keyOf r.t]) :=
      Option.some.inj (face.symm.trans exactFace)
    have vf : v ym = some (37,[(tab side).base.data.keyOf r.t]) := by
      simpa only [show yp.opposite = ym from rfl,val] using vface
    rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage _ v).mp vstock with
      ⟨z,rfl⟩ | extra
    · have bad := Tile.Construction.Select.ShapeIdx.no_ym37 side
        (Tile.Construction.Orientation.SelectSourceContact.even_slot_at z)
      have eq := Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
        _ z.slot.2.1 z.row ym (37,[(tab side).base.data.keyOf r.t]) vf
      exact False.elim (bad eq)
    · obtain ⟨key,whole⟩ := Tile.Construction.Orientation.SelectExtras.source_coverage side v extra ym
        (by rw [vf]; exact Option.some_ne_none _)
      have code : (tab side).base.data.keyOf r.t = Tile.Construction.Orientation.SelectExtras.keyCode key := by
        rw [whole,Tile.Construction.Orientation.SelectExtras.source_input] at vf
        exact ((List.cons.inj (congrArg Prod.snd (Option.some.inj vf))).1).symm
      exact ⟨last,rfl,key,code,whole⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Head.EvenOutRegistration



end

-- source: Tile.Construction.Select.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.WordTrace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.Ancestry

/-- Every proper prefix of an encoded SELECT word ends in an active
state of the original even table. The output list is arbitrary and retained. -/
theorem even_output_prefix_active (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (side : Fin 4)
    {W : Nat} {v out : List Bool} {p k t : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (hpath : OutputPath (Tile.Construction.Family.Select.evenData side) 3 (v.take k) out t)
    (hk : k < v.length) :
    4 ≤ (Tile.Construction.Family.Select.evenData side).keyOf t := by
  obtain ⟨_, dig, cb, probe, hfr, _, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p, s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  obtain ⟨hph, _⟩ := render_phRun cc hfr (selInMarks (p, s)) rfl
  have hT := Tile.Construction.Select.TraceProved.selTraceFact_tab side
  have hop := hpath.erase
  rw [← tab_data side] at hop ⊢
  cases k with
  | zero =>
    simp only [List.take_zero] at hop
    have ht := optPath_nil_eq hop
    rw [ht, ← tab_start side]
    exact hT.start
  | succ k =>
    by_contra hn
    have hlive : (Tile.Construction.Labels.SelExhaustion.tab side).base.data.keyOf t < 4 := by
      omega
    rw [hv', List.take_succ_cons] at hop
    cases hop with
    | cons _ _ _ _ r hr hs hb hk0 hrest =>
      obtain ⟨x, hx, hx0, hxt⟩ := hT.header r.t
        (OptPath.cons _ _ _ _ r hr (by rw [hs, tab_start side]) hb
          (by rw [tab_start side]; exact hk0) (OptPath.nil _))
      have hpre : ((body ++ [Sym.E]).flatMap encF).take k <+:
          (body ++ [Sym.E]).flatMap encF := List.take_prefix _ _
      have heq := trace_body hT body x hx (rowF_sel cc (p, s))
        (by rw [hx0]; exact hph) _ t hpre
        (by rw [hxt]; exact hrest) hlive
      have hlen := congrArg List.length heq
      rw [List.length_take] at hlen
      rw [hv', List.length_cons] at hk
      omega

/-- The exact original prospective row extends the path at every column.
Its target is active whenever the extended input is still a proper prefix. -/
theorem cbp_column_prefix_active
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (side : Fin 4)
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {odd : Bool} {column : Fin v.length}
    (tr : CbpColumn side odd 3 v column) (heven : odd = false) :
    4 ≤ (cbpData side odd).keyOf tr.state ∧
      OutputPath (cbpData side odd) 3 (v.take (column.val + 1))
        (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t ∧
      (column.val + 1 < v.length →
        4 ≤ (cbpData side odd).keyOf tr.row.t) := by
  subst odd
  have hcurrent : 4 ≤ (cbpData side false).keyOf tr.state :=
    even_output_prefix_active code hcode side hEnc tr.path column.isLt
  have hstep :
      OutputPath (cbpData side false) tr.state
        [tr.row.b] [tr.row.bp] tr.row.t :=
    .cons tr.state tr.row.b [] [] tr.row.t tr.row
      tr.row_mem tr.source_eq rfl hcurrent (.nil tr.row.t)
  have hext :
      OutputPath (cbpData side false) 3 (v.take (column.val + 1))
        (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t := by
    rw [List.take_add_one, List.getElem?_eq_getElem column.isLt,
      Option.toList_some, ← tr.read_eq]
    exact tr.path.append hstep
  exact ⟨hcurrent, hext, fun hnext =>
    even_output_prefix_active code hcode side hEnc hext hnext⟩

section Tower

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Original registered SELECT data below the Tower height.
Both encoding and parity are discharged from that genuine finite prefix. -/
theorem tower_select_station_prefix_active
    (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs : (T.1 p hp).source = .selectStation role choice) :
    role.odd = false ∧
      4 ≤ (cbpData role.side role.odd).keyOf role.trace.state ∧
      OutputPath (cbpData role.side role.odd) 3
        (role.word.bits.take (role.column.val + 1))
        (role.trace.writtenPrefix ++ [role.trace.row.bp])
        role.trace.row.t ∧
      (role.column.val + 1 < role.word.bits.length →
        4 ≤ (cbpData role.side role.odd).keyOf role.trace.row.t) := by
  have hreg :
      ((ancT raw n T).registration ((K raw n).occ p hp)).source =
        .selectStation role choice := by
    rw [ancT_source,
      reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨src, context, index, hlt, hsrc,
      hw, hside, heven, hframe⟩ :=
    Tile.Construction.Select.Input.select_station_input (ancT raw n T)
      ((K raw n).occ p hp) role choice hreg
  obtain ⟨a, s, hEnc⟩ :=
    Tile.Construction.Tower.SelectInput.select_station_encodes
      raw n T p hp role choice hs
  exact ⟨heven,
    cbp_column_prefix_active code hcode role.side hEnc role.trace heven⟩

/-- The same producer in the original SourceRegistration consumer's
prevOf context. No encoding or parity premise is added. -/
theorem raw_select_station_prefix_active
    (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs :
      (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
        .selectStation role choice) :
    role.odd = false ∧
      4 ≤ (cbpData role.side role.odd).keyOf role.trace.state ∧
      OutputPath (cbpData role.side role.odd) 3
        (role.word.bits.take (role.column.val + 1))
        (role.trace.writtenPrefix ++ [role.trace.row.bp])
        role.trace.row.t ∧
      (role.column.val + 1 < role.word.bits.length →
        4 ≤ (cbpData role.side role.odd).keyOf role.trace.row.t) := by
  exact tower_select_station_prefix_active
    raw n T p (hc ▸ hp) role choice hs

end Tower

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (occList readGuard exitGuard)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station frame_nbr frame_direction contact_numeric)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Only the original short pre-choice prefixes are compared. -/
theorem prefix_shapes (side : Fin 4) (b bp bp' : Bool) :
    ((tab side).base.data.slots b bp).take (cut b) =
      ((tab side).base.data.slots b bp').take (cut b) := by
  fin_cases side <;> cases b <;> cases bp <;> cases bp' <;> rfl

theorem prefix_closed (side : Fin 4) (b bp : Bool) :
    (((tab side).base.data.slots b bp).take (cut b)).all
      (fun x => Data.closedB x.2.1 [Sel.s] && decide (x.2.2 = Mode.plain)) = true := by
  fin_cases side <;> cases b <;> cases bp <;> rfl

theorem choice_at (side : Fin 4) (b bp : Bool) :
    (((tab side).base.data.slots b bp)[cut b]?).map (fun x => x.2.2) = some Mode.choice := by
  fin_cases side <;> cases b <;> cases bp <;> rfl

theorem choice_cut (side : Fin 4) (b bp : Bool) (i : Nat) :
    ((((tab side).base.data.slots b bp).take (i+1)).any Tile.Construction.Tower.ChoiceCut.isChoice =
        true) ↔
      cut b ≤ i := by
  constructor
  · intro hit
    by_contra hn
    have hi : i+1 ≤ cut b := by omega
    obtain ⟨x,hx,hchoice⟩ := List.any_eq_true.mp hit
    have mem : x ∈ (((tab side).base.data.slots b bp).take (cut b)) :=
      List.mem_of_mem_take (by
        rw [List.take_take,Nat.min_eq_left hi]
        exact hx)
    have h := List.all_eq_true.mp (prefix_closed side b bp) x mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have bad : Mode.plain=Mode.choice := h.2 ▸ (of_decide_eq_true hchoice : x.2.2=Mode.choice)
    cases bad
  · intro hi
    obtain ⟨x,hx,hmode⟩ : ∃ x,
        ((tab side).base.data.slots b bp)[cut b]? = some x ∧ x.2.2 = Mode.choice := by
      have h := choice_at side b bp
      cases eq : ((tab side).base.data.slots b bp)[cut b]? with
      | none => simp only [eq,Option.map_none] at h; cases h
      | some x => exact ⟨x,rfl,Option.some.inj (by simpa [eq] using h)⟩
    apply List.any_eq_true.mpr
    refine ⟨x,List.mem_of_getElem? (i := cut b) ?_,?_⟩
    · rw [List.getElem?_take_of_lt (by omega)]
      exact hx
    · simp only [Tile.Construction.Tower.ChoiceCut.isChoice,hmode,decide_true]

theorem prefix_tiles (side : Fin 4) (r r' : Row) (read : r.b = r'.b)
    (source : r.s = r'.s) (i : Nat) (hi : i ≤ cut r.b) :
    ((station (tab side).base.data r).take i) =
      ((station (tab side).base.data r').take i) := by
  let D := (tab side).base.data
  have shapes : (D.slots r.b r.bp).take i = (D.slots r'.b r'.bp).take i := by
    have h := congrArg (List.take i) (prefix_shapes side r.b r.bp r'.bp)
    simp only [List.take_take,Nat.min_eq_left hi] at h
    simpa only [read] using h
  simp only [station,← List.map_take]
  rw [← shapes]
  apply List.map_congr_left
  intro x hx
  have hx' : x ∈ (D.slots r.b r.bp).take (cut r.b) := by
    apply List.mem_of_mem_take
    rw [List.take_take,Nat.min_eq_left hi]
    exact hx
  have hc := List.all_eq_true.mp (prefix_closed side r.b r.bp) x hx'
  simp only [Bool.and_eq_true] at hc
  have closed := hc.1
  apply congrArg (fun t : PTile => (x.1,t))
  symm
  apply D.closedB_sound x.2.1 [Sel.s] closed r r'
  simp only [List.map_cons,List.map_nil,evalSel,source]

theorem entries_route (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (a : Bool)
    (ha : (tab side).base.data.rowOf r.s r.b a = r) :
    RouteOKC (srcSys (tab side)) (selIndex (srcSys (tab side)))
      (occList r.b false).toFinset (entries side r a) := by
  let s : Fin (tab side).base.data.n := ⟨r.s,(((tab side).base.data.mem_rows r).mp hr).1⟩
  have h := (srcSys_obligations (tab side)).route s (r.b,a) false (by simp)
  dsimp only [s] at h
  have bp := congrArg Row.bp ha
  change ((tab side).base.data.pick r.s r.b a).1 = r.bp at bp
  simpa only [Data.driver,ha,bp,entries,Data.carried_union_parent] using h

theorem entries_get (side : Fin 4) (r : Row) (a : Bool) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]?=some x) :
    (entries side r a)[j]?=some ((tab side).base.data.slotEntry r
      ((tab side).base.data.altOf r.s r.b a) x) := by
  have bound := (List.getElem?_eq_some_iff.mp hx).1
  dsimp only [entries]
  rw [List.getElem?_append_left (by simpa only [List.length_map] using bound),List.getElem?_map,hx]
  rfl

theorem entries_end (side : Fin 4) (r : Row) (a : Bool) :
    (entries side r a)[((tab side).base.data.slots r.b r.bp).length]?=
      some ((tab side).base.data.exitMove false (pos 31 1 0) r,none) := by
  dsimp only [entries]
  rw [List.getElem?_append_right (by simp only [List.length_map]; omega)]
  simp only [List.length_map,Nat.sub_self,List.getElem?_cons_zero]

theorem entries_at {S : System 3 Label} {ix : PortIndex 3 Label}
    (l : List (Entry 3 Label)) (occ : Finset (Position 3))
    (h : RouteOKC S ix occ l) (i : Nat) (hi : i+1 < l.length) :
    ∃ out, LocalStepC S ix (occ ∪ ((l.take i).map (fun x => x.1.1)).toFinset)
      (l[i]'(by omega)).1 out (l[i+1]'hi) := by
  induction l generalizing occ i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      obtain ⟨step,rest⟩ := h
      cases i with
      | zero => simpa using step
      | succ i =>
        have ht : i+1 < (y::ys).length := by simp only [List.length_cons] at hi ⊢; omega
        obtain ⟨out,ho⟩ := ih (insert x.1.1 occ) rest i ht
        refine ⟨out,?_⟩
        have eq : insert x.1.1 occ ∪ (((y::ys).take i).map (fun a => a.1.1)).toFinset =
            occ ∪ (((x::y::ys).take (i+1)).map (fun a => a.1.1)).toFinset := by
          ext p
          simp [List.take_succ_cons,or_assoc,or_left_comm,or_comm]
        simpa only [List.getElem_cons_succ,eq] using ho

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem strip_mem (r : SelectStationRole) (ch : Option EntryRef) (need : Need)
    (mem : need ∈ strip r.word r.frame) :
    need.position ∈ (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,Option.elim_some,needs]
  exact List.mem_map.mpr ⟨need,mem,rfl⟩

theorem station_last (r : SelectStationRole)
    (last : r.slot.val+1 = ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length) :
    r.localPosition = Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot r.side r.odd r.trace.row.b
      r.trace.row.bp
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl r.slot.val last
  simp only [SelectStationRole.localPosition,SelectStationRole.station,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem,
        hx]
  rfl

theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch)
    (free : (history.placement c).position ∉ (AuthSource.selectStation r ch :
        AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos (-1) 1 0))) : False := by
  by_cases first : r.column.val = 0
  · apply free
    have hm := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch
      ⟨.parent,r.frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ (by simp [strip])
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using hm
  · obtain ⟨last,choice,reg,word,side,odd,frame,column,hlast⟩ :=
      Tile.Construction.Select.GuideOccupied.station_anc T (history.rank p) p (hc ▸ hp) rfl r ch
        registered (r.column.val-1) (by omega)
    obtain ⟨g,hg,hsrc⟩ := reg
    have node := (T.1 g hg).node_eq
    rw [hsrc] at node
    have lastpos : last.position = last.frame.place (Position.translate
        (cbpStationOrigin last.side last.odd last.word.bits.length last.column.val)
            (pos 31 1 0)) := by
      change last.frame.place last.localPosition = _
      rw [station_last last hlast]
    apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c g (by omega)
    have hpos : (history.placement g).position=last.position := (congrArg Prod.fst node).symm
    rw [lastpos] at hpos
    simp only [word,side,odd,frame,column,atCell] at hpos
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell r.side r.odd
        r.word.bits.length
      (r.column.val-1) (by have := r.column.isLt; omega)
    have geometry : r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length (r.column.val-1)) (pos 31 1 0)) =
        r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos (-1) 1 0)) := by
      apply congrArg r.frame.place
      simpa only [show r.column.val-1+1 = r.column.val from by omega,
        Tile.Construction.Passes.Cbp.StationLinks.tpos] using step
    exact hpos.trans (geometry.trans atCell.symm)

theorem read_occupied (r : SelectStationRole) (ch : Option EntryRef) :
    r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (readGuard r.trace.row.b)) ∈
      (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.read r.column.val (r.word.bits.get r.column),r.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          r.word.bits.length r.column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (r.word.bits.get r.column)))⟩ : Need) ∈
            strip r.word r.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨r.column,List.mem_finRange r.column,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,r.trace.read_eq]
  rfl

theorem exit_occupied (r : SelectStationRole) (ch : Option EntryRef) :
    r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (exitGuard (decide (r.column.val+1=r.word.bits.length)))) ∈
      (AuthSource.selectStation r ch : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.exit r.column.val (decide (r.column.val+1=r.word.bits.length)),r.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          r.word.bits.length r.column.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (r.column.val+1=r.word.bits.length))))⟩ : Need) ∈ strip r.word r.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨r.column,List.mem_finRange r.column,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed) r ch _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  rfl

theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch) (even : r.odd = false)
    (free : (history.placement c).position ∉ (AuthSource.selectStation r ch :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (notReset : q ≠ pos 31 2 0)
    (occupied : q ∈ (occList r.trace.row.b false).toFinset ∪
      (((station (tab r.side).base.data r.trace.row).take r.slot.val).map Prod.fst).toFinset)
    (atCell : (history.placement c).position = r.frame.place
      (Position.translate (cbpStationOrigin r.side false r.word.bits.length r.column.val) q)) :
          False := by
  rcases Finset.mem_union.mp occupied with hcut | hprior
  · simp only [occList,exitGuard,ite_false,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at hcut
    rcases hcut with rfl | rfl | eq
    · exact producer_occupied T c hc p hp r ch registered free (by simpa only [even] using atCell)
    · apply free
      rw [atCell]
      simpa only [even] using read_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
    · exact notReset eq
  · apply free
    rw [atCell]
    unfold AuthSource.Blk
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    change _ ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst
    rw [Tile.Construction.Tower.BlockedOccupied.station_prior]
    simpa only [Tile.Construction.Tower.BlockedOccupied.selPre,station,← List.map_take,List.map_map,
      even,even_data,Function.comp_def] using
      List.mem_map.mpr (show ∃ m ∈ (station (tab r.side).base.data r.trace.row).take r.slot.val,
        r.frame.place (Position.translate (cbpStationOrigin r.side false r.word.bits.length
            r.column.val) m.1) =
          r.frame.place (Position.translate (cbpStationOrigin r.side false r.word.bits.length
              r.column.val) q) from
        let ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hprior)
        ⟨m,hm,by rw [hq]⟩)

theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source = .selectStation r ch) (even : r.odd = false) :
    (∃ key : Tile.Construction.Family.SelectKeyedRoute.Key,
      r.column.val+1=r.word.bits.length ∧
      r.slot.val+1=((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length ∧
      (cbpData r.side r.odd).keyOf
          r.trace.row.t=Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key ∧
      (history.placement c).position=r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 2 0)) ∧
      (history.placement c).tile=renderSelect r.side r.odd
        ((cbpData r.side r.odd).head (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
            key))) ∨
    (∃ a : Bool, (tab r.side).base.data.rowOf r.trace.row.s r.trace.row.b a=r.trace.row ∧
      ∃ (out : Direction 3) (v : PTile), v ∈ (nextEntry r even a).tiles ∧
      (history.placement c).position=(placed r (nextEntry r even a).1).1 ∧
      (history.placement c).tile=renderSelect r.side r.odd v) := by
  let D := (tab r.side).base.data
  let xs := D.slots r.trace.row.b r.trace.row.bp
  let O := cbpStationOrigin r.side false r.word.bits.length r.column.val
  have bound : r.slot.val < xs.length := by simpa only [even,even_data] using r.slot.isLt
  let x := xs[r.slot.val]'bound
  have hx : xs[r.slot.val]?=some x := List.getElem?_eq_getElem bound
  have current : (r.position,r.tile) = placed r (x.1,D.tile x.2.1 r.trace.row) := by
    simp only [SelectStationRole.position,SelectStationRole.localPosition,SelectStationRole.tile,
      SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
      Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem,
          placed,even,even_data]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr r.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile _ _
      at bond
  have hr : r.trace.row ∈ D.rows := by simpa only [even,even_data] using r.trace.row_mem
  rw [show r.tile=renderSelect r.side false (D.tile x.2.1 r.trace.row) from
    (congrArg Prod.snd current).trans (by simp only [placed,even])] at bond
  obtain ⟨e,he,recv⟩ := contact_numeric r.side r.trace.row hr r.slot.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : r.frame.direction e=(raw.parent c).direction.opposite := by
    rw [frame_direction r.side r.frame r.frame_eq]
    exact he.symm
  have native : (history.placement c).position=r.frame.place
      (Position.translate O (nbr x.1 e)) := by
    have cp : r.position=r.frame.place (Position.translate O x.1) :=
      (congrArg Prod.fst current).trans (by simp only [placed,even]; rfl)
    rw [position,cp,← dir,frame_nbr]
  rcases recv with ⟨first,rfl⟩ | ⟨v,hv,other⟩
  · have head := (tab r.side).base.wf.head r.trace.row.b r.trace.row.bp
    rw [List.head?_eq_getElem?] at head
    rw [first] at hx
    have eq : x=(pos (-1) 1 1,D.luKind,Mode.plain) :=
      (Option.some.inj (head.symm.trans hx)).symm
    have prod : nbr x.1 zm=pos (-1) 1 0 := by
      rw [eq]
      change nbr (pos (-1) 1 1) zm=pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp r ch registered free
      (by simpa only [prod,O,even] using native)).elim
  · by_cases reset : nbr x.1 e=pos 31 2 0
    · left
      obtain ⟨_,face,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
      rw [he,render_face] at face
      obtain ⟨l,hl,_⟩ := Option.map_eq_some_iff.mp face
      obtain ⟨last,ed,key,keyEq,whole⟩ := Tile.Construction.Head.EvenOutRegistration.reset_receiver
        r.side r.trace.row hr r.slot.val x hx e l hl v hv reset
      have colLast : r.column.val+1=r.word.bits.length := by
        by_contra hn
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
        simpa only [even,native,reset,O,exitGuard,hn,decide_false,Bool.false_eq_true,ite_false]
            using block
      refine ⟨key,colLast,?_,?_,?_,?_⟩
      · simpa only [even,even_data] using last
      · cases key <;> simpa only
                          [even,even_data,
          Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId,
          Tile.Construction.Orientation.SelectExtras.keyCode] using keyEq
      · simpa only [even,O,reset] using native
      · rw [other,whole,even,even_data]
        congr 1
        have hh : ∀ side : Fin 4, ∀ k : Tile.Construction.Family.SelectKeyedRoute.Key,
            Tile.Construction.Orientation.SelectExtras.sourceHead k=(tab side).base.data.head
              (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId k) := by
          intro side k
          fin_cases side <;> cases k <;> rfl
        exact hh r.side key
    · right
      obtain ⟨a,ha⟩ := Tile.Construction.Orientation.SelectOccurrence.rowOf_exists D
          (tab r.side).base.wf r.trace.row hr
      have cert := entries_route r.side r.trace.row hr a ha
      obtain ⟨out,step⟩ := entries_at (entries r.side r.trace.row a) _ cert r.slot.val
          (next_bound r even a)
      have cur : ((entries r.side r.trace.row a)[r.slot.val]'(by
          have := next_bound r even a; omega)).1 =
          (x.1,D.tile x.2.1 r.trace.row) := by
        have opt := entries_get r.side r.trace.row a r.slot.val x hx
        have boundE : r.slot.val<(entries r.side r.trace.row a).length := by
          have := next_bound r even a
          omega
        have eq := Option.some.inj ((List.getElem?_eq_getElem boundE).symm.trans opt)
        exact congrArg Prod.fst eq
      rw [cur] at step
      have incoming : v ∈ indexedIncoming (srcSys (tab r.side)) (selIndex (srcSys (tab r.side)))
          (D.tile x.2.1 r.trace.row) e := by
        rw [exactAt_selIndex (srcSys (tab r.side)) rfl _ e]
        exact hv
      have forced : e=out := by
        by_contra neq
        rcases step.other e neq with occupied | empty
        · apply occupied_excluded T c hc p hp r ch registered even free (nbr x.1 e) reset _ native
          have eq : ((entries r.side r.trace.row a).take r.slot.val).map (fun x => x.1.1) =
              ((station D r.trace.row).take r.slot.val).map Prod.fst := by
            unfold entries
            rw [List.take_append_of_le_length (by simpa only [List.length_map] using Nat.le_of_lt
                                                    bound)]
            simp only [station,← List.map_take,List.map_map]
            dsimp only [Data.slotEntry,Function.comp_def]
          simpa only [eq] using occupied
        · rw [empty] at incoming
          exact Finset.notMem_empty _ incoming
      subst e
      refine ⟨a,ha,out,v,?_,?_,?_⟩
      · exact step.receivers ▸ incoming
      · simpa only [nextEntry,placed,even,O,Prod.fst,step.position] using native
      · simpa only [even] using other

theorem choice_index (side : Fin 4) (b bp : Bool) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots b bp)[j]? = some x) (hm : x.2.2=Mode.choice) : j=cut b := by
  have all : (((tab side).base.data.slots b bp).zipIdx).all
      (fun z => !(decide (z.1.2.2=Mode.choice)) || decide (z.2=cut b)) = true := by
    fin_cases side <;> cases b <;> cases bp <;> rfl
  have h := List.all_eq_true.mp all (x,j) (List.mem_zipIdx_iff_getElem?.mpr hx)
  simpa only [hm,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem roleAt_seen (r : SelectStationRole) (even : r.odd=false) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (hj : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length)
    (observed : r.trace.row=row ∨ r.slot.val+1≤cut r.trace.row.b) :
    r.sourcePrefix = (roleAt r row hr hs hb (r.slot.val+1) hj).sourcePrefix.take
        (r.slot.val+1) := by
  rcases observed with eq | short
  · exact Tile.Construction.Select.EdgeRebase.serial_sourcePrefix r _ rfl rfl rfl rfl rfl eq rfl
  · have h := congrArg (List.map (placed r)) (prefix_tiles r.side r.trace.row row hb.symm hs.symm _
      short)
    simpa only [station,← List.map_take,List.map_map,placed,roleAt,
      SelectStationRole.sourcePrefix,List.take_take,Nat.min_eq_left (Nat.le_succ _),even,even_data,
      Function.comp_def,renderSelect] using h

theorem station_choice (r : SelectStationRole) (even : r.odd=false) (ch : Option EntryRef)
    (c p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (before : r.ChoiceBinding history p ch) (row : Row)
    (hr : row ∈ (cbpData r.side r.odd).rows) (hs : row.s=r.trace.row.s) (hb : row.b=r.trace.row.b)
    (hj : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length)
    (fixed : row=r.trace.row ∨ ch=none ∧ r.slot.val+1=cut r.trace.row.b)
    (node : ((roleAt r row hr hs hb (r.slot.val+1) hj).position,
      (roleAt r row hr hs hb (r.slot.val+1) hj).tile)=
      ((history.placement c).position,(history.placement c).tile)) :
    ∃ ch', (roleAt r row hr hs hb (r.slot.val+1) hj).ChoiceBinding history c ch' ∧
      SelectChoiceStep ch ch' (.birth (history.rank c)) false ∧
      SelectStationEdge r (roleAt r row hr hs hb (r.slot.val+1) hj) := by
  let after := roleAt r row hr hs hb (r.slot.val+1) hj
  have seen : r.sourcePrefix=after.sourcePrefix.take (r.slot.val+1) :=
    roleAt_seen r even row hr hs hb hj (by
      rcases fixed with eq | ⟨_,hc⟩
      · exact Or.inl eq.symm
      · exact Or.inr (Nat.le_of_eq hc))
  have edge : SelectStationEdge r after := by
    rcases fixed with eq | ⟨none,hcut⟩
    · exact .serial r after rfl rfl rfl rfl rfl eq.symm rfl rfl rfl
    · apply SelectStationEdge.pending r after
      · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,seen⟩
        exact (by simpa only [none,SelectStationRole.ChoiceBinding] using before)
      · rfl
  cases old : ch with
  | some ref =>
    have eq : row=r.trace.row := by
      rcases fixed with eq | ⟨hn,_⟩
      · exact eq
      · simp [old] at hn
    obtain ⟨i,hi,mode,bind,past⟩ := (by simpa only [old,SelectStationRole.ChoiceBinding] using
                                            before)
    refine ⟨some ref,?_,?_,edge⟩
    · change ∃ i : Fin ((cbpData r.side r.odd).slots row.b row.bp).length, i.val ≤ r.slot.val+1 ∧ _
      subst row
      refine ⟨i,by omega,mode,bind,?_⟩
      rcases past with h | eq
      · cases ref <;> first | exact Or.inl trivial | exact Or.inl (lt_trans h hp)
      · left
        rw [eq]
        exact hp
    · simp [SelectChoiceStep,old]
  | none =>
    have miss : r.choiceReached=false := by
        simpa only [old,SelectStationRole.ChoiceBinding] using before
    by_cases hit : after.choiceReached=true
    · have cutBefore : r.slot.val < cut r.trace.row.b := by
        have not : ¬cut r.trace.row.b≤r.slot.val := by
          intro h
          have hc := (choice_cut r.side r.trace.row.b r.trace.row.bp r.slot.val).mpr h
          change (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).take
            (r.slot.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice=false at miss
          have miss' : (((tab r.side).base.data.slots r.trace.row.b r.trace.row.bp).take
              (r.slot.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice=false := by
            simpa only [even,even_data] using miss
          rw [hc] at miss'
          cases miss'
        omega
      have cutAfter : cut row.b≤r.slot.val+1 := by
        apply (choice_cut r.side row.b row.bp (r.slot.val+1)).mp
        change (((tab r.side).base.data.slots row.b row.bp).take (r.slot.val+1+1)).any
          (fun slot : Slot => decide (slot.2.2=Mode.choice))=true
        simpa only [after,roleAt,SelectStationRole.choiceReached,even,even_data,
            Tile.Construction.Tower.ChoiceCut.isChoice] using hit
      have index : r.slot.val+1=cut row.b := by rw [hb] at cutAfter ⊢; omega
      have mode : (((cbpData r.side r.odd).slots row.b row.bp).get
          ⟨r.slot.val+1,hj⟩).2.2=Mode.choice := by
        have h := choice_at r.side row.b row.bp
        have hj' : r.slot.val+1<((tab r.side).base.data.slots row.b row.bp).length := by
          simpa only [even,even_data] using hj
        have eq := List.getElem?_eq_getElem hj'
        rw [← index,eq,Option.map_some,Option.some.injEq] at h
        simpa only [even,even_data,List.get_eq_getElem] using h
      refine ⟨some (.birth (history.rank c)),?_,?_,edge⟩
      · change ∃ i : Fin ((cbpData r.side r.odd).slots row.b row.bp).length, i.val≤r.slot.val+1 ∧ _
        refine ⟨⟨r.slot.val+1,hj⟩,Nat.le_refl _,mode,?_,Or.inr rfl⟩
        change history.Binds (.birth (history.rank c)) after.position after.tile
        change history.lookup (history.rank c)=some (after.position,after.tile)
        rw [history.lookup_rank,node]
      · simp [SelectChoiceStep,old]
    · have hn : after.choiceReached=false := Bool.eq_false_of_not_eq_true hit
      refine ⟨none,hn,?_,edge⟩
      simp [SelectChoiceStep,old]

theorem next_station (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c=n) (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (r : SelectStationRole) (ch : Option EntryRef) (even : r.odd=false)
    (before : r.ChoiceBinding history p ch)
    (a : Bool) (ha : (tab r.side).base.data.rowOf r.trace.row.s r.trace.row.b a=r.trace.row)
    (v : PTile) (member : v ∈ (nextEntry r even a).tiles)
    (next : r.slot.val+1<((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length)
    (position : (history.placement c).position=(placed r (nextEntry r even a).1).1)
    (tile : (history.placement c).tile=renderSelect r.side r.odd v) :
    ∃ after ch', SelectStationEdge r after ∧
      SelectChoiceStep ch ch' (.birth (history.rank c)) false ∧
      after.ChoiceBinding history c ch' ∧
      (after.position,after.tile)=((history.placement c).position,(history.placement c).tile) := by
  let D := (tab r.side).base.data
  have next' : r.slot.val+1<(D.slots r.trace.row.b r.trace.row.bp).length := by
    simpa only [even,even_data] using next
  let x := (D.slots r.trace.row.b r.trace.row.bp)[r.slot.val+1]'next'
  have hx : (D.slots r.trace.row.b r.trace.row.bp)[r.slot.val+1]?=some x :=
      List.getElem?_eq_getElem next'
  have entry : nextEntry r even a=D.slotEntry r.trace.row (D.altOf r.trace.row.s r.trace.row.b a)
      x := by
    have opt := entries_get r.side r.trace.row a (r.slot.val+1) x hx
    exact Option.some.inj ((List.getElem?_eq_getElem (next_bound r even a)).symm.trans opt)
  rw [entry] at position member
  have choices : v=D.tile x.2.1 r.trace.row ∨
      (x.2.2=Mode.choice ∧ ∃ alt, D.altOf r.trace.row.s r.trace.row.b a=some alt ∧ v=alt) := by
    simp only [Data.slotEntry,Entry.tiles] at member
    split_ifs at member with mode
    · cases eq : D.altOf r.trace.row.s r.trace.row.b a with
      | none => simp only [eq,Finset.mem_singleton] at member; exact Or.inl member
      | some alt =>
        simp only [eq,Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with eqv | eqv
        · exact Or.inl eqv
        · exact Or.inr ⟨mode,alt,rfl,eqv⟩
    · exact Or.inl (Finset.mem_singleton.mp member)
  rcases choices with eqv | ⟨mode,alt,altEq,eqv⟩
  · let after := roleAt r r.trace.row r.trace.row_mem rfl rfl (r.slot.val+1) next
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · simpa only [after,roleAt,SelectStationRole.position,SelectStationRole.localPosition,
          SelectStationRole.station,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
          List.get_eq_getElem,even,even_data,placed,Data.slotEntry] using position.symm
      · rw [tile,eqv]
        simp only [after,roleAt,SelectStationRole.tile,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem,even,even_data]
        rfl
    obtain ⟨ch',bound,step,edge⟩ := station_choice r even ch c p hp before r.trace.row
        r.trace.row_mem
      rfl rfl next (Or.inl rfl) node
    exact ⟨after,ch',edge,step,bound,node⟩
  · let row := D.rowOf r.trace.row.s r.trace.row.b (!a)
    have rowMem : row ∈ D.rows := (tab r.side).base.wf.rowOf_mem r.trace.row.s
      ((D.mem_rows r.trace.row).mp (by simpa only [even,even_data] using r.trace.row_mem)).1
          r.trace.row.b (!a)
    have altTile : alt=D.tile (D.choiceKind r.trace.row.b row.bp) row := by
      dsimp only [Data.altOf] at altEq
      split_ifs at altEq with len
      · exact (Option.some.inj altEq).symm
    have idx : r.slot.val+1=cut r.trace.row.b := choice_index r.side _ _ _ x hx mode
    have rowIndex : cut r.trace.row.b < (D.slots row.b row.bp).length := by
      have h := choice_at r.side row.b row.bp
      cases eq : (D.slots row.b row.bp)[cut row.b]? with
      | none =>
          change Option.map (fun x : Slot => x.2.2) ((D.slots row.b row.bp)[cut row.b]?) = _ at h
          rw [eq] at h
          cases h
      | some y => exact (List.getElem?_eq_some_iff.mp eq).1
    have nb : r.slot.val+1<((cbpData r.side r.odd).slots row.b row.bp).length := by
      simpa only [even,even_data,idx,Data.rowOf,row] using rowIndex
    let after := roleAt r row (by simpa only [even,even_data] using rowMem) rfl rfl (r.slot.val+1)
        nb
    have firstChoice : ch=none := by
      cases old : ch with
      | none => rfl
      | some ref =>
        obtain ⟨i,hi,hm,-⟩ := (by simpa only [old,SelectStationRole.ChoiceBinding] using before)
        have hxi := List.getElem?_eq_getElem i.isLt
        have atChoice := choice_index r.side r.trace.row.b r.trace.row.bp i.val
          (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).get i)
          (by simpa only [even,even_data,List.get_eq_getElem] using hxi) hm
        omega
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      have yhead := (tab r.side).base.wf.choice row.b row.bp
      let y := (D.slots row.b row.bp)[r.slot.val+1]'(by simpa only [even,even_data] using nb)
      have hy : (D.slots row.b row.bp)[r.slot.val+1]?=some y :=
        List.getElem?_eq_getElem (by simpa only [even,even_data] using nb)
      have yMode : y.2.2=Mode.choice := by
        have h := choice_at r.side row.b row.bp
        have eqcut : cut row.b=r.slot.val+1 := idx.symm
        change Option.map (fun x : Slot => x.2.2) ((D.slots row.b row.bp)[cut row.b]?)=some
            Mode.choice at h
        rw [eqcut,hy,Option.map_some] at h
        exact Option.some.inj h
      have yKind : y.2.1=D.choiceKind row.b row.bp := by
        have h := List.all_eq_true.mp yhead y (List.mem_of_getElem? hy)
        simpa only [yMode,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h
      have xy : x.1=y.1 := by
        have generic : ∀ (side : Fin 4) (b bp bp' : Bool),
            (((tab side).base.data.slots b bp)[cut b]?).map Prod.fst =
              (((tab side).base.data.slots b bp')[cut b]?).map Prod.fst := by
          intro side b bp bp'
          fin_cases side <;> cases b <;> cases bp <;> cases bp' <;> rfl
        have eq := generic r.side r.trace.row.b r.trace.row.bp row.bp
        change (((D.slots r.trace.row.b r.trace.row.bp)[cut r.trace.row.b]?).map Prod.fst)=
            (((D.slots row.b row.bp)[cut row.b]?).map Prod.fst) at eq
        rw [← idx,hx,show cut row.b=r.slot.val+1 from idx.symm,hy] at eq
        exact Option.some.inj eq
      apply Prod.ext
      · simpa only [after,roleAt,SelectStationRole.position,SelectStationRole.localPosition,
          SelectStationRole.station,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
          List.get_eq_getElem,even,even_data,placed,Data.slotEntry,xy] using position.symm
      · rw [tile,eqv,altTile]
        simp only [after,roleAt,SelectStationRole.tile,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem,even,even_data]
        rw [show (D.slots row.b row.bp)[r.slot.val+1]'_=y from rfl,yKind]
        rfl
    obtain ⟨ch',bound,step,edge⟩ := station_choice r even ch c p hp before row
      (by simpa only [even,even_data] using rowMem) rfl rfl nb (Or.inr ⟨firstChoice,idx⟩) node
    exact ⟨after,ch',edge,step,bound,node⟩

/-- Complete node producer for an original SELECT station parent. The old
record stays fixed; only an unbound pending alias may acquire its actual
choice row, with every previously observed full tile retained. -/
theorem select_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c=n) (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (hpar : (raw.parent c).atom.ref=.birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source=.selectStation r ch) :
    ∃ s : AuthSource code hcode hseed,
      s.move=((history.placement c).position,(history.placement c).tile) ∧
      s.ChoiceBound history c ∧ AuthSourceEdge (.birth (history.rank c)) (.selectStation r ch)
          s := by
  obtain ⟨even,active,extended,nextActive⟩ := raw_select_station_prefix_active raw n T c hc p hp r
      ch registered
  have before : r.ChoiceBinding history p ch := by
    simpa only [registered,AuthSource.ChoiceBound] using (prevOf T c hc p hp).choice_bound
  obtain reset | ⟨a,ha,out,v,member,position,tile⟩ :=
                  actual_next T c hc p hp hpar r ch registered even
  · obtain ⟨key,colLast,last,keyEq,position,tile⟩ := reset
    let ex : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit r.word r.side r.odd 3 :=
      ⟨r.column,colLast,r.trace,key,keyEq⟩
    let after : SelectReturnRole := ⟨r.word,r.side,r.odd,r.frame,r.frame_eq,ex,true,
      ⟨0,by simp only
              [if_true,Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
              List.length_singleton]; omega⟩⟩
    obtain ⟨ref,choiceEq⟩ := Tile.Construction.Tower.ChoiceCut.select_last_choice_some r history p
        ch last before
    have boundOld : r.ChoiceBinding history p (some ref) := choiceEq ▸ before
    obtain ⟨i,hi,mode,bind,past⟩ := boundOld
    have boundNew : (AuthSource.selectReturn after ref : AuthSource code hcode hseed).ChoiceBound
        history c := by
      constructor
      · change ex.choiceBinding r.frame ref (simulator code hcode hseed).seed history.lookup
        refine ⟨i,by change i.val≤((cbpData r.side r.odd).slots r.trace.row.b
                        r.trace.row.bp).length; have := r.slot.isLt; omega,mode,?_⟩
        exact bind
      · rcases past with h | eq
        · cases ref <;> first | trivial | exact lt_trans h hp
        · rw [eq]
          exact hp
    have node : (after.position,after.tile)=((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · change r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0))=(history.placement c).position
        exact position.symm
      · change renderSelect r.side r.odd
          ((cbpData r.side r.odd).head ((cbpData r.side r.odd).keyOf r.trace.row.t))=
            (history.placement c).tile
        rw [keyEq]
        exact tile.symm
    refine ⟨.selectReturn after ref,node,boundNew,?_⟩
    rw [choiceEq]
    exact AuthSourceEdge.selectReset r after ref ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,last,rfl,rfl⟩
  · by_cases next : r.slot.val+1<((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp).length
    · obtain ⟨after,ch',edge,step,bound,node⟩ := next_station T c hc p hp r ch even before a ha
        v member next position tile
      refine ⟨.selectStation after ch',node,bound,?_⟩
      apply AuthSourceEdge.selectStation r after ch ch' edge
      have column : r.column.val=after.column.val := by
        cases edge with
        | serial _ _ _ _ col _ _ _ _ => exact col
        | pending ref _ => exact ref.2.2.2.2.1
        | nextColumn _ _ _ _ _ _ col _ _ => omega
      simpa only [column,ne_eq,not_true_eq_false,decide_false] using step
    · let D := (tab r.side).base.data
      have last : r.slot.val+1=((cbpData r.side r.odd).slots r.trace.row.b
          r.trace.row.bp).length := by
        have := r.slot.isLt
        omega
      have lastD : r.slot.val+1=(D.slots r.trace.row.b r.trace.row.bp).length := by
        simpa only [even,even_data] using last
      have entry : nextEntry r even a=(D.exitMove false (pos 31 1 0) r.trace.row,none) := by
        have opt := entries_end r.side r.trace.row a
        change (entries r.side r.trace.row a)[(D.slots r.trace.row.b r.trace.row.bp).length]?=_
            at opt
        rw [← lastD] at opt
        exact Option.some.inj ((List.getElem?_eq_getElem (next_bound r even a)).symm.trans opt)
      have receiver : v=D.luTile r.trace.row.t := by
        rw [entry] at member
        change v ∈ ({D.luTile r.trace.row.t} : Finset PTile) at member
        exact Finset.mem_singleton.mp member
      have launchPos : (history.placement c).position=r.frame.place (Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val) (pos 31 1 1)) := by
        rw [entry] at position
        have cell : nbr (pos 31 1 0) zp=pos 31 1 1 := by decide
        simpa only [placed,Data.exitMove,Bool.false_eq_true,ite_false,cell] using position
      have notLast : r.column.val+1<r.word.bits.length := by
        by_contra hn
        have colLast : r.column.val+1=r.word.bits.length := by have := r.column.isLt; omega
        obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
        rw [registered] at free
        apply free
        rw [launchPos]
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed) r ch
        simpa only [colLast,decide_true,exitGuard,ite_true] using block
      let col : Fin r.word.bits.length := ⟨r.column.val+1,notLast⟩
      let bit := r.word.bits[col.val]'col.isLt
      have targetBound : r.trace.row.t<D.n := by
        have mem := (D.mem_rows r.trace.row).mp (by simpa only [even,even_data] using
                                                        r.trace.row_mem)
        exact ((tab r.side).base.wf.opts_prop r.trace.row.s mem.1 r.trace.row.b).2.2 _ mem.2
      let row := D.rowOf r.trace.row.t bit false
      have rowMem : row ∈ (cbpData r.side r.odd).rows := by
        rw [even,even_data]
        exact (tab r.side).base.wf.rowOf_mem r.trace.row.t targetBound bit false
      let tr : SelectColumn r.side r.odd r.word.bits col :=
        ⟨r.trace.writtenPrefix++[r.trace.row.bp],r.trace.row.t,extended,row,rowMem,rfl,rfl⟩
      have firstPos : 0<((cbpData r.side r.odd).slots row.b row.bp).length := by
        have h := (tab r.side).base.wf.head row.b row.bp
        rw [even,even_data]
        exact List.length_pos_of_mem (List.mem_of_mem_head? h)
      let after : SelectStationRole := ⟨r.word,r.side,r.odd,col,tr,⟨0,firstPos⟩,r.frame,r.frame_eq⟩
      have headAt : ((cbpData r.side r.odd).slots row.b row.bp)[0]?=
          some (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) := by
        rw [even,even_data]
        simpa only [List.head?_eq_getElem?] using (tab r.side).base.wf.head row.b row.bp
      have hlocal : after.localPosition=Position.translate
          (cbpStationOrigin r.side r.odd r.word.bits.length col.val) (pos (-1) 1 1) := by
        simp only [after,SelectStationRole.localPosition,SelectStationRole.station,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
              Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
              List.get_eq_getElem]
        rw [show ((cbpData r.side r.odd).slots row.b row.bp)[0]'_=
          (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) from
            Option.some.inj ((List.getElem?_eq_getElem firstPos).symm.trans headAt)]
      have tiles : after.tile=renderSelect r.side r.odd (D.luTile r.trace.row.t) := by
        have htile := (tab r.side).base.wf.tile_lu row
        simp only [after,SelectStationRole.tile,SelectStationRole.station,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile,
            Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile,
          Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,List.get_eq_getElem]
        rw [show ((cbpData r.side r.odd).slots row.b row.bp)[0]'_=
          (pos (-1) 1 1,(cbpData r.side r.odd).luKind,Mode.plain) from
            Option.some.inj ((List.getElem?_eq_getElem firstPos).symm.trans headAt)]
        change renderSelect r.side r.odd ((cbpData r.side r.odd).tile
          (cbpData r.side r.odd).luKind row)=_
        simp only [even,even_data,htile]
        rfl
      have point : Position.translate (cbpStationOrigin r.side r.odd r.word.bits.length col.val)
          (pos (-1) 1 1)=
          Position.translate (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
              (pos 31 1 1) := by
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val r.side r.odd _ col.val col.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val r.side r.odd _ r.column.val
              r.column.isLt]
        funext axis
        fin_cases axis <;> simp [col,Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have node : (after.position,after.tile)=((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change r.frame.place after.localPosition = _
          rw [hlocal,point,launchPos]
        · rw [tiles,tile,receiver]
      have bound : after.ChoiceBinding history c none := by
        change (((cbpData r.side r.odd).slots row.b row.bp).take 1).any
          (fun slot => decide (slot.2.2=Mode.choice))=false
        cases eq : (cbpData r.side r.odd).slots row.b row.bp with
        | nil => simp [eq]
        | cons x xs =>
          simp only [eq,List.getElem?_cons_zero,Option.some.injEq] at headAt
          simp only [eq,List.take_succ_cons,List.take_zero,List.any_cons,List.any_nil,headAt]
          rfl
      refine ⟨.selectStation after none,node,bound,?_⟩
      apply AuthSourceEdge.selectStation r after ch none
      · exact .nextColumn r after rfl rfl rfl rfl last rfl rfl rfl rfl
      · have neq : r.column.val≠after.column.val := by change r.column.val≠col.val; dsimp
                                                          [col]; omega
        unfold SelectChoiceStep
        rw [if_pos (decide_eq_true_eq.mpr neq)]

/-- Every actual raw birth whose registered parent is an original SELECT
station is admitted, over all columns, ordinals and original choice rows.
Encoding, parity, activity, guard occupancy and live reset data are all
produced internally from the given strict-past Tower and positive contact. -/
theorem raw_select_station_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c=n)
    (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (hpar : (raw.parent c).atom.ref=.birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source=.selectStation r ch) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨s,node,bound,edge⟩ := select_station_node T c hc p hp hpar r ch registered
  refine admit_birth raw c p hp (prevOf T c hc) hpar s node bound ?_ ?_ ?_ ?_
  · cases edge <;> trivial
  · cases edge <;> trivial
  · simpa only [registered] using edge
  · intro d hd
    rw [hd] at edge
    cases edge

end

end Tile.Construction.Select.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.StationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Select.WordTrace in
open Tile.Construction.Select.PrefixEffect in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.BirthChain in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select.Data (occList readGuard exitGuard) in
open Tile.Construction.Labels.SelExhaustion (tab srcSys σk) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Head.EvenCbpRegistration (even_data station) in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts (Admitted) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c=n) (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c) (hpar : (raw.parent c).atom.ref=.birth (history.rank p)) (r : SelectStationRole) (ch : Option EntryRef) (registered : (prevOf T c hc p hp).source=.selectStation r ch),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Select.StationRegistration.raw_select_station_admitted_proof
end
