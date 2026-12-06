-- Prove2me | solution 1 for Tile.Construction.Seed.KeyClassification.classA_sourceRole
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:24:41.128041+00:00
-- url     : https://prove2.me/submissions/fc749dc4-b96f-42f0-93df-0934a4e5cdde

import Definitions.hex_0f.hex_e0.Def_Tile_Construction_Seed_KeyClassification
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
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
import Init.Data.String.Lemmas.Pattern.Split.Basic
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
import Init.Util
import Init.WF
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Data.Multiset.Range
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
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.KeyClassification
section

set_option autoImplicit false

namespace Tile.Construction.Seed.KeyClassification

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile stationCount)

theorem direction_surjective : Function.Surjective
    Tile.Construction.Family.Seed.direction := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

theorem sameFaces_eq {u v : PhysicalTile 3 String}
    (h : SameFaces u v) : u = v := by
  funext d
  obtain ⟨j, rfl⟩ := direction_surjective d
  exact h j

/-- The runtime class-A entries of each committed branch template are exactly
the positioned source TDN.12 station, guide, and fork rows. -/
theorem classA_base_false :
    classAGeneratedRows false false false = classASourceRows false := by
  decide +kernel

theorem classA_base_true :
    classAGeneratedRows true false false = classASourceRows true := by
  decide +kernel

theorem classA_flags_false : ∀ f l : Bool,
    classAGeneratedRows false f l = classAGeneratedRows false false false := by
  intro f l
  cases f <;> cases l <;> decide +kernel

theorem classA_flags_true : ∀ f l : Bool,
    classAGeneratedRows true f l = classAGeneratedRows true false false := by
  intro f l
  cases f <;> cases l <;> decide +kernel

theorem classA_source_eq_generated :
    ∀ b f l : Bool, classAGenerated b f l = classASource b := by
  intro b f l
  change (classAGeneratedRows b f l).toFinset = (classASourceRows b).toFinset
  cases b
  · rw [classA_flags_false f l, classA_base_false]
  · rw [classA_flags_true f l, classA_base_true]

theorem station_base_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBaseRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hpass : (11 : Tile.Construction.Passes.Tdn.Core.Pass) = ⟨11, by decide⟩ := by decide
  refine ⟨.station b ⟨i, ?_⟩, ?_⟩
  · simpa only [stationCount, hpass] using hi
  · simp only [sourceTile, hpass]
    rfl

theorem station_bridge_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationBridgeRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  simp only [stationBridgeRows, List.mem_append] at hr
  rcases hr with hn | hr
  · unfold stationNorthBridgeRows at hn
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
    exact ⟨.stationBridge b .north k, rfl⟩
  · unfold stationReturnBridgeRows at hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨.stationBridge b .returning k, rfl⟩

theorem station_sheared_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ stationShearedRows b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  unfold stationShearedRows at hr
  obtain ⟨m, hm, hrow⟩ := List.mem_flatMap.mp hr
  have hbase : atRow m.1 m.2 ∈ stationBaseRows b :=
    List.mem_map.mpr ⟨m, hm, rfl⟩
  let p : Tile.Construction.Passes.Tdn.Core.Parity := false
  by_cases hn : m.1 = Tile.Construction.Passes.Tdn.Station.outerShift
      (Tile.Construction.Passes.Tdn.Station.northAfter p)
  · have hn' : m.1 =
        Tile.Construction.Passes.Tdn.Station.outerShift
            (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
    simp only [if_pos hn', List.mem_append] at hrow
    rcases hrow with hb | hs
    · apply station_bridge_row_mem b r
      change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
      exact List.mem_append.mpr (Or.inl hb)
    · simp only [List.mem_singleton] at hs
      subst r
      exact station_base_row_mem b _ hbase
  · by_cases hret : m.1 =
        Tile.Construction.Passes.Tdn.Station.outerShift
            (Tile.Construction.Passes.Tdn.Station.returnAfter p)
    · have hn' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
      have hret' : m.1 =
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.returnAfter false) := hret
      simp only [if_neg hn', if_pos hret', List.mem_append] at hrow
      rcases hrow with hb | hs
      · apply station_bridge_row_mem b r
        change r ∈ stationNorthBridgeRows b ++ stationReturnBridgeRows b
        exact List.mem_append.mpr (Or.inr hb)
      · simp only [List.mem_singleton] at hs
        subst r
        exact station_base_row_mem b _ hbase
    · have hn' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.northAfter false) := hn
      have hret' : m.1 ≠
          Tile.Construction.Passes.Tdn.Station.outerShift
              (Tile.Construction.Passes.Tdn.Station.returnAfter false) := hret
      simp only [if_neg hn', if_neg hret', List.nil_append,
        List.mem_singleton] at hrow
      subst r
      exact station_base_row_mem b _ hbase

theorem guide_row_mem (r : PRow) (hr : r ∈ guideRows) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨.guide i, rfl⟩

theorem fork_row_mem (r : PRow) (hr : r ∈ forkRows) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  simp only [forkRows, List.mem_singleton] at hr
  subst r
  exact ⟨.fork, rfl⟩

theorem classA_source_row_mem (b : Bool) (r : PRow)
    (hr : r ∈ classASource b) :
    ∃ role : SourceRole, faceRow (sourceTile role) = r.2 := by
  change r ∈ (stationShearedRows b ++ guideRows ++ forkRows).toFinset at hr
  rw [List.mem_toFinset] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((hstation | hguide) | hfork)
  · exact station_sheared_row_mem b r hstation
  · exact guide_row_mem r hguide
  · exact fork_row_mem r hfork

theorem faceRow_injective {u v : PhysicalTile 3 String}
    (h : faceRow u = faceRow v) : u = v := by
  apply sameFaces_eq
  intro j
  exact congrFun h j

/-- Retain the exact TDN.12/e constructor of every runtime class-A entry.
This importer explicitly depends on the existing generated-row certificate
`classA_source_eq_generated`; it is not a new source-only reconstruction. -/
theorem classA_sourceRole_proof (b f l : Bool) (e : Tile.Construction.Seed.Columns.Entry)
    (he : e ∈ Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l)
    (hroute : e.route = false) (hr : RuntimeOnly e.tile) :
    ∃ role : SourceRole, mapTile labelName e.tile = sourceTile role := by
  have hp : ¬PrivateFace e.tile := by
    rintro ⟨j, a, ha⟩
    have hbound := hr (Tile.Construction.Family.Seed.direction j) a.val ha
    exact (Nat.not_lt.mpr hbound) a.isLt
  have hfilter : e ∈ (Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l).filter
      (fun x => !x.route && !(decide (PrivateFace x.tile))) := by
    simpa [hroute, hp] using he
  have hrow : ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)) ∈
      classAGenerated b f l := by
    unfold classAGenerated
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨e, hfilter, rfl⟩
  rw [classA_source_eq_generated] at hrow
  obtain ⟨role, hfaces⟩ := classA_source_row_mem b _ hrow
  exact ⟨role, faceRow_injective hfaces.symm⟩

end Tile.Construction.Seed.KeyClassification



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.KeyClassification in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSeed in
open Tile.Construction.Seed.MacroSeedGlue in
open Tile.Construction.Seed.Inventory in
open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile stationCount) in
theorem solution :
    ∀ (b f l : Bool) (e : Tile.Construction.Seed.Columns.Entry)
    (he : e ∈ Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l)
    (hroute : e.route = false) (hr : RuntimeOnly e.tile),
    ∃ role : SourceRole, mapTile labelName e.tile = sourceTile role :=
  @Tile.Construction.Seed.KeyClassification.classA_sourceRole_proof
end
