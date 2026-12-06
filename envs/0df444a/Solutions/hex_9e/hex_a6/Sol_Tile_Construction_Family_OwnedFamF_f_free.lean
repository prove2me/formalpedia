-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamF.f_free
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T22:24:01.03684+00:00
-- url     : https://prove2.me/submissions/199ddcb9-d2ff-4664-9baa-59f234299070

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_1f.hex_48.Def_Tile_Construction_Passes_Delay_StemClash
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Theorems.hex_c8.hex_28.Thm_Tile_Construction_Family_OwnedFamF_FTrv_trv_stem
import Theorems.hex_1e.hex_ae.Thm_Tile_Construction_Family_OwnedFamF_FLft_lft_stem
import Theorems.hex_01.hex_20.Thm_Tile_Construction_Family_OwnedFamF_FTdm_tdm_stem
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Core
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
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
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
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
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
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
import Mathlib.Tactic.Linarith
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

/-- Membership: a standard frame generator, or (on odd frames) a source role's standard
image, which is itself a frame generator. -/
theorem mem_stock_family_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family j).stock ↔
      (∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t) ∨
      ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
        seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) = t) := by
  rw [← mem_stock_baseFamily_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨-, r, rfl⟩)
    · exact h
    · exact seedRuntimeImage_mem_base j r

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).gen i ∈
      (Tile.Construction.Family.F0.family j).stock := Tile.Construction.Family.Family.mem_stock.mpr
          ⟨i, rfl⟩
  rcases (Tile.Construction.Family.F0.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (Tile.Construction.Family.F0.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- A common prefix does not change a clash. -/
theorem clash_append_left : ∀ (x a b : List Char), Clash (x ++ a) (x ++ b) = Clash a b
  | [], _, _ => rfl
  | c :: x, a, b => by
    simp only [List.cons_append, Clash, bne_self_eq_false, Bool.false_or]
    exact clash_append_left x a b

/-- A clash survives extending both sides, as a `Clash` fact. -/
theorem clash_mono : ∀ {a b : List Char} (c d : List Char), Clash a b = true →
    Clash (a ++ c) (b ++ d) = true
  | [], _, _, _, h => by simp [Clash] at h
  | _ :: _, [], _, _, h => by simp [Clash] at h
  | x :: xs, y :: ys, c, d, h => by
    simp only [List.cons_append, Clash, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (clash_mono c d h)

/-- Separation from a clash with every head. -/
theorem sep_of_clash {p : String} {H : List String}
    (h : ∀ q ∈ H, Clash p.toList q.toList = true) : Sep p H := by
  intro q hq
  have hc := h q hq
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- The port words are prefix-free once closed by `[` (a fact about 14 short words). -/
theorem northPorts_clash :
    ∀ w ∈ northPorts.map String.toList, ∀ w' ∈ northPorts.map String.toList, w ≠ w' →
    Clash (w ++ ['[']) (w' ++ ['[']) = true := by decide +kernel

/-- Two base continuations: different ports clash in the port word, the same port in what
follows `[`. -/
theorem port_clash {w w' t q : List Char} (u : List Char)
    (hw : w ∈ northPorts.map String.toList) (hw' : w' ∈ northPorts.map String.toList)
    (htq : Clash t q = true) : Clash (w ++ '[' :: t) (w' ++ '[' :: (q ++ u)) = true := by
  by_cases e : w = w'
  · subst e
    rw [clash_append_left]
    simp only [Clash, bne_self_eq_false, Bool.false_or]
    have h := clash_mono [] u htq
    rwa [List.append_nil] at h
  · have h := clash_mono t (q ++ u) (northPorts_clash w hw w' hw' e)
    simpa only [List.append_assoc, List.singleton_append] using h

/-- A base stem `northBase ++ port ++ "[" ++ t` separates from a covered `H` when `t` clashes
with every continuation of `Q`. -/
theorem sep_cover_north {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {w : List Char} (hw : w ∈ northPorts.map String.toList) (p : String) {t : List Char}
    (hp : p.toList = northBase.toList ++ (w ++ '[' :: t)) (hq : ∀ q ∈ Q, Clash t q = true) :
    Sep p H := by
  apply sep_of_clash
  intro h hh
  rw [hp]
  rcases c h hh with ⟨w', hw', q, hq', u, hu⟩ | ⟨_, hc⟩
  · rw [hu, clash_append_left]
    exact port_clash u hw hw' (hq q hq')
  · have h' := clash_mono (w ++ '[' :: t) [] hc
    rwa [List.append_nil] at h'

/-- Any other stem separates from a covered `H` by one clash with `northBase` and its clashes
with the literal heads `HO`. -/
theorem sep_cover_other {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    (p : String) (hb : Clash p.toList northBase.toList = true)
    (ho : ∀ h ∈ HO, Clash p.toList h.toList = true) : Sep p H := by
  apply sep_of_clash
  intro h hh
  rcases c h hh with ⟨w', _, q, _, u, hu⟩ | ⟨hmem, _⟩
  · rw [hu]
    have h' := clash_mono [] (w' ++ '[' :: (q ++ u)) hb
    rwa [List.append_nil] at h'
  · exact ho h hmem

/-- **Cover check for a stem list.** The stems `P`, decoded once, are classified by `E`; one
Boolean check over `E` separates every stem from a covered `H`. -/
theorem sep_cover_entries {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String} {E : List (Option (List Char × List Char) × List Char)}
    {NB : List Char} {PL HOL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hP : P.map String.toList = E.map Prod.snd)
    (hE : E.all (entryOK Q NB PL HOL) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp
  have hm : p.toList ∈ E.map Prod.snd := hP ▸ List.mem_map_of_mem hp
  obtain ⟨⟨o, s⟩, he, hs⟩ := List.mem_map.mp hm
  have hx : entryOK Q NB PL HOL (o, s) = true := List.all_eq_true.mp hE (o, s) he
  dsimp only at hs
  subst hs
  rcases o with _ | ⟨w, t⟩
  · simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hb, ho⟩ := hx
    exact sep_cover_other c p (by rw [hNB]; exact hb)
      (fun h hh => ho _ (hHO ▸ List.mem_map_of_mem hh))
  · simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨⟨hst, hw⟩, hq⟩ := hx
    exact sep_cover_north c (hPL ▸ hw) p (by rw [hNB]; exact hst) hq

/-- **Cover check for a head list.** The heads `H`, decoded once, are checked by one Boolean
pass (`headOK`), instead of one certificate per head. -/
theorem cover_of_check {Q : List (List Char)} {HO H : List String} {NB : List Char}
    {PL HOL HL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hH : H.map String.toList = HL)
    (hc : HL.all (headOK Q NB PL HOL) = true) : NorthCover Q HO H := by
  intro h hh
  have hm : h.toList ∈ HL := hH ▸ List.mem_map_of_mem hh
  have hx := List.all_eq_true.mp hc h.toList hm
  simp only [headOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hx
  rcases hx with ⟨w, hw, q, hq, hpre⟩ | ⟨hmem, hcl⟩
  · obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    refine Or.inl ⟨w, hPL ▸ hw, q, hq, u, ?_⟩
    rw [hNB, ← hu]
    simp only [List.append_assoc, List.cons_append]
  · refine Or.inr ⟨?_, by rw [hNB]; exact hcl⟩
    rw [← hHO] at hmem
    obtain ⟨h', hh', he⟩ := List.mem_map.mp hmem
    have e : h' = h := by
      calc h' = String.ofList h'.toList := (String.ofList_toList).symm
        _ = String.ofList h.toList := by rw [he]
        _ = h := String.ofList_toList
    exact e ▸ hh'

/-- `sep_cover_entries` with the entries computed by `classify`. -/
theorem sep_cover_auto {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String}
    (hE : ((P.map String.toList).map (fun pc =>
        (classify northBase.toList (northPorts.map String.toList) pc, pc))).all
        (entryOK Q northBase.toList (northPorts.map String.toList) (HO.map String.toList)) = true) :
    ∀ p ∈ P, Sep p H :=
  sep_cover_entries c rfl rfl rfl (by simp [List.map_map]) hE

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamFStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

/-- Every head is a base label `northBase ++ port ++ "[o,o:kQ" ++ …` or a head of `hOther`
(which clashes with `northBase`): one Boolean check over the heads
(`Tile.Construction.Passes.Delay.StemClash.cover_of_check`). -/
theorem H_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [qL] hOther H := by
    (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
        exact Tile.Construction.Passes.Delay.StemClash.cover_of_check rfl rfl rfl rfl
            (by decide +kernel)))

theorem fRest_sep : ∀ p ∈ fRest, Sep p H := by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (exact Tile.Construction.Passes.Delay.StemClash.sep_cover_auto H_cover (by decide +kernel)))

theorem fHead_sep : ∀ p ∈ fHead, Sep p H := by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
                                                   exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
                                                       (by decide +kernel)))

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- `northBase`, the port words, the tails and the listed stems as character lists. -/
def northBaseC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',']

def northPortsC : List (List Char) :=
  [['l', 'o'],
   ['l', 'n'],
   ['b', 'i'],
   ['c', 'p'],
   ['b', 'r', 'a', 'n', 'c', 'h'],
   ['q'],
   ['d'],
   ['s', 'a'],
   ['s', 't', 'o', 'r', 'e'],
   ['n', 'p'],
   ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g'],
   ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p'],
   ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r'],
   ['r', 'e', 't', 'u', 'r', 'n']]

def tailsC : List (List Char) :=
  [['e'],
   ['o', ',', 'o', ':', 'k', 'T'],
   ['o', ',', 'o', ':', 'k', 'D'],
   ['o', ',', 'o', ':', 'k', 'L']]

def stemsC : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'Q', '6', 'S', 'E', 'R', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'b'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'd'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u'],
   ['c', '4', '3', '-', 'r', '1', '-', 's', 'h', 'e', 'a', 'r', '['],
   ['U', 'N', 'U', 'S', 'E', 'D', '-', 'E', 'X', 'C', 'U', 'R', 'S', 'I', 'O', 'N', '-', 'L', 'A', 'B', 'E', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',']]

theorem northBaseC_eq : Tile.Construction.Passes.Delay.StemClash.northBase.toList = northBaseC := by decide +kernel

theorem northPortsC_eq : Tile.Construction.Passes.Delay.StemClash.northPorts.map String.toList = northPortsC := by decide +kernel

theorem stemsC_eq : (fRest ++ fHead).map String.toList = stemsC := by decide +kernel

/-- The search `stem_lit` ran, on the characters of a label: a base stem `northBase ++ port ++ "[" ++
tail` whose tail clashes with `qL`, or a listed stem of `fRest`/`fHead`, as a prefix. -/
def stemCheck (l : List Char) : Bool :=
  (northBaseC.isPrefixOf l && northPortsC.any fun w => tailsC.any fun t =>
      (w ++ '[' :: t).isPrefixOf (l.drop northBaseC.length) && Tile.Construction.Passes.Delay.StemClash.Clash t qL) ||
    stemsC.any fun p => p.isPrefixOf l

/-- Soundness of `stemCheck`: `sep_cover_north` for a base stem, `fRest_sep`/`fHead_sep` otherwise. -/
theorem Pre.of_check {s : String} (h : stemCheck s.toList = true) : Pre s := by
  simp only [stemCheck, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.isPrefixOf_iff_prefix] at h
  rcases h with ⟨hb, w, hw, t, -, hp, hq⟩ | ⟨p, hp, hps⟩
  · rw [← northPortsC_eq] at hw
    refine Pre.intro (p := String.ofList (northBaseC ++ (w ++ '[' :: t)))
      (Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover hw _ (t := t)
        (by rw [String.toList_ofList, northBaseC_eq])
        (fun q hq' => by rw [List.mem_singleton.1 hq']; exact hq)) ?_
    rw [String.toList_ofList, ← List.prefix_iff_eq_append.1 hb]
    exact (List.prefix_append_right_inj _).2 hp
  · rw [← stemsC_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases List.mem_append.1 hq with hq | hq
    · exact Pre.intro (fRest_sep q hq) hps
    · exact Pre.intro (fHead_sep q hq) hps

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A stemmed label is outside the odd Q6SER namespace.** -/
theorem Stem.not_headIn {ℓ : String} (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- Append closure available to the source-grammar proofs without changing the legacy provider. -/
theorem Pre.extend {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem Pre.of_sep {p : String} (hp : Sep p H) : Pre p :=
  Pre.intro hp (List.prefix_refl _)

theorem stemTail_clash (tail : StemTail) :
    ∀ q ∈ [qL], Tile.Construction.Passes.Delay.StemClash.Clash tail.word.toList q = true := by
  cases tail <;> decide

theorem Pre.north {w : String} (hw : w ∈ Tile.Construction.Passes.Delay.StemClash.northPorts)
    (tail : StemTail) :
    Pre (Tile.Construction.Passes.Delay.StemClash.northBase ++ w ++ "[" ++ tail.word) := by
  apply Pre.of_sep
  apply Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover
    (w := w.toList) (List.mem_map_of_mem hw) _ (t := tail.word.toList)
  · simp only [String.toList_append,
      show ("[" : String).toList = ['['] from rfl,
      List.append_assoc, List.singleton_append]
  · exact stemTail_clash tail

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

end Shared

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

/-- Every DELAY label is spelled (after frame tagging) with a separated literal head: north17
station ports and guide ports through the parity to the root `DLY.`, reset starts to the
token initial (`DLY…`, `INVALID…`), west-chain and route ports at the family, the unused
excursion fallback, and the gate base `lo[<parity>,<parity>:kTRV.H`. -/
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact dly_north_stem _ _
  | guide μ p next port =>
    obtain ⟨r, hr⟩ := NP.dly_ssn next
    cases port <;> cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
        Tile.Construction.Passes.Delay.StateView.stateName]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
  | excursion μ p k port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact Stem.lit (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))
  | resetStart μ p token =>
    cases p
    · dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
      (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
          ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))))
    · cases token with
      | live key =>
        cases key <;>
          (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
              Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
                Tile.Construction.Passes.Delay.WestSpelling.keySpell]
           (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
               ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                   String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
      | dormant state =>
        dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
            Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
          Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell]
        split
        · split <;> (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
                        ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))))
        · (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
              ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                  String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
  | route μ p k port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
  | gate μ p =>
    cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.F0DelayTagged.gateBase,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a

end FTrv

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF.FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-- A stem of the list `fRest` is a stemmed label on its own. -/
theorem stem_ofRest {p : String} (hp : List.Mem p fRest) : Stem p :=
  ⟨p, "", fRest_sep p hp, String.append_empty.symm⟩

/-- The north17 base stem of a port word at parity `e` (`Pre.north`, spelled as the TDN station
labels spell it). -/
theorem pre_northE {w : String}
    (hw : List.Mem w Tile.Construction.Passes.Delay.StemClash.northPorts) :
    Pre ("c43-r1-north[north17[base," ++ w ++ "[e") := by
  have h := Pre.north hw .even
  simpa only [Tile.Construction.Passes.Delay.StemClash.northBase, StemTail.word,
      String.append_assoc, String.reduceAppend]
    using h

/-- The north17 base stem of a port word at parity `o` before a `T` state root. -/
theorem pre_northT {w : String}
    (hw : List.Mem w Tile.Construction.Passes.Delay.StemClash.northPorts) :
    Pre ("c43-r1-north[north17[base," ++ w ++ "[o,o:kT") := by
  have h := Pre.north hw .travel
  simpa only [Tile.Construction.Passes.Delay.StemClash.northBase, StemTail.word,
      String.append_assoc, String.reduceAppend]
    using h

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) = "TDN." by decide]⟩

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName]; ((
                                                                                            (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                                                                                Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                                                                                String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

/-- The shear label begins with the stem `c43-r1-shear[` of `fRest`. -/
theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  have e : ("c43-r1-shear[tdn," : String) = "c43-r1-shear[" ++ "tdn," := by decide
  unfold shearSpelling
  rw [e]
  exact (((((stem_ofRest (by unfold fRest; ((repeat (first | exact List.Mem.head _ | apply List.Mem.tail))))).append _).append _).append _).append
    _).append _

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; ((
                                         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

/-- The reset start: the key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  have ee : ("c43-r1-reset-start[e," : String) = "c43-r1-reset-start[e" ++ "," := by decide
  have eo : ("c43-r1-reset-start[o,TDN" : String) = "c43-r1-reset-start[o,T" ++ "DN" := by
    decide
  have el : ("c43-r1-reset-start[o,Q6SER-land]" : String) =
      "c43-r1-reset-start[o,Q6SER-l" ++ "and]" := by decide
  cases p
  · dsimp only [resetStart]
    simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
    rw [ee]
    exact (((stem_ofRest (by unfold fRest; ((repeat (first | exact List.Mem.head _ | apply List.Mem.tail))))).append _).append _).append _
  · dsimp only [resetStart, keyName]
    split
    · simp only [Tile.Construction.Passes.Tdn.Core.parityName, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend]
      rw [eo]
      exact (((stem_ofRest (by unfold fRest; ((repeat (first | exact List.Mem.head _ | apply List.Mem.tail))))).append _).append _).append _
    · simp only [Tile.Construction.Passes.Tdn.Core.parityName, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend]
      rw [el]
      exact (stem_ofRest (by unfold fRest; ((repeat (first | exact List.Mem.head _ | apply List.Mem.tail))))).append _

/-- The gate launch after a pass.  Pass twelve launches the Q6SER HEAD station: at parity `o`
this is the launch literal, which begins with `loH`. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))

/-- A TDN station label: `north17[base,<family>[<parity>,<parity>:kTDN.…`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family
        (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.baseLab northBase
      Tile.Construction.Passes.Tdn.Station.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append ("," ++ stateName j false ++ r ++ "]" ++ "]]")
    have e : ("[e" : String) = "[" ++ "e" := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte, e,
      String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  exact localLab_stem _ _ _ _ 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .even) 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .travel)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdn.Station.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdn.Core.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family does. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (family f0 : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  exact routeLabel_stem1 _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.head _)
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail")

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) := by
  exact routeLabel_stem _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.head _)
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail-fork")

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) := by
  exact routeLabel_stem _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.head _)
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  exact routeLabel_stem1 _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.head _)
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) := by
  exact routeLabel_stem _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.head _)
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est-in")

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  exact routeLabel_stem1 _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.head _)
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est")

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) := by
  exact routeLabel_stem _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-a"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.head _)
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "rrive")

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) := by
  exact routeLabel_stem _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-u"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.tail _
                                                                              (List.Mem.head _)
                                                                            )
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "pper")

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  exact routeLabel_stem1 _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[h"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.head _)
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ead")

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact localLab_stem _ _ _ _
                                                                                                  (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                  (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                              | exact transitionLab_stem _ _ _ _ _
                                                                                                  (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                  (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact lo_stem _ _ _
                                   | exact shear_stem _ _
                                   | exact guideIn_stem _ _
                                   | exact guideEdge_stem _ _ _
                                   | exact guideFork_stem _ _
                                   | exact resetStart_stem _ _
                                   | exact nextLaunch_stem _ _
                                   | exact localLab_stem _ _ _ _
                                       (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                       (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                   | exact transitionLab_stem _ _ _ _ _
                                       (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                       (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                   | exact sa_stem _ _ _
                                   | exact bridgeLab_stem _ _ _ _ _
                                   | exact tailEdge_stem _ _ _
                                   | exact tailFork_stem _ _
                                   | exact lowerStart_stem _ _ _
                                   | exact lowerEdge_stem _ _ _ _
                                   | exact westIn_stem _ _
                                   | exact westEdge_stem _ _ _
                                   | exact westArrive_stem _ _
                                   | exact upperStart_stem _ _
                                   | exact headEdge_stem _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact lo_stem _ _ _
                                                                        | exact shear_stem _ _
                                                                        | exact guideIn_stem _ _
                                                                        | exact guideEdge_stem _ _ _
                                                                        | exact guideFork_stem _ _
                                                                        | exact resetStart_stem _ _
                                                                        | exact nextLaunch_stem _ _
                                                                        | exact localLab_stem _ _ _ _
                                                                            (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                            (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                        | exact transitionLab_stem _ _ _ _ _
                                                                            (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                            (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                        | exact sa_stem _ _ _
                                                                        | exact bridgeLab_stem _ _ _ _ _
                                                                        | exact tailEdge_stem _ _ _
                                                                        | exact tailFork_stem _ _
                                                                        | exact lowerStart_stem _ _ _
                                                                        | exact lowerEdge_stem _ _ _ _
                                                                        | exact westIn_stem _ _
                                                                        | exact westEdge_stem _ _ _
                                                                        | exact westArrive_stem _ _
                                                                        | exact upperStart_stem _ _
                                                                        | exact headEdge_stem _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact lo_stem _ _ _
            | exact shear_stem _ _
            | exact guideIn_stem _ _
            | exact guideEdge_stem _ _ _
            | exact guideFork_stem _ _
            | exact resetStart_stem _ _
            | exact nextLaunch_stem _ _
            | exact localLab_stem _ _ _ _
                (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
            | exact transitionLab_stem _ _ _ _ _
                (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
            | exact sa_stem _ _ _
            | exact bridgeLab_stem _ _ _ _ _
            | exact tailEdge_stem _ _ _
            | exact tailFork_stem _ _
            | exact lowerStart_stem _ _ _
            | exact lowerEdge_stem _ _ _ _
            | exact westIn_stem _ _
            | exact westEdge_stem _ _ _
            | exact westArrive_stem _ _
            | exact upperStart_stem _ _
            | exact headEdge_stem _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact lo_stem _ _ _
                                                                                         | exact shear_stem _ _
                                                                                         | exact guideIn_stem _ _
                                                                                         | exact guideEdge_stem _ _ _
                                                                                         | exact guideFork_stem _ _
                                                                                         | exact resetStart_stem _ _
                                                                                         | exact nextLaunch_stem _ _
                                                                                         | exact localLab_stem _ _ _ _
                                                                                             (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                         | exact transitionLab_stem _ _ _ _ _
                                                                                             (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                         | exact sa_stem _ _ _
                                                                                         | exact bridgeLab_stem _ _ _ _ _
                                                                                         | exact tailEdge_stem _ _ _
                                                                                         | exact tailFork_stem _ _
                                                                                         | exact lowerStart_stem _ _ _
                                                                                         | exact lowerEdge_stem _ _ _ _
                                                                                         | exact westIn_stem _ _
                                                                                         | exact westEdge_stem _ _ _
                                                                                         | exact westArrive_stem _ _
                                                                                         | exact upperStart_stem _ _
                                                                                         | exact headEdge_stem _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ 
      (by
        exact Pre.north (w := "return")
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.head _)
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
          .even) 
              (by
                exact Pre.north (w := "return")
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.head _)
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                  .travel)
  · split
    · exact transitionLab_stem _ _ _ _ _ 
        (by
          exact Pre.north (w := "return")
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.head _)
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
            .even) 
                (by
                  exact Pre.north (w := "return")
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.head _)
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                    .travel)
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact lo_stem _ _ _
                                                                          | exact shear_stem _ _
                                                                          | exact guideIn_stem _ _
                                                                          | exact guideEdge_stem _ _ _
                                                                          | exact guideFork_stem _ _
                                                                          | exact resetStart_stem _ _
                                                                          | exact nextLaunch_stem _ _
                                                                          | exact localLab_stem _ _ _ _
                                                                              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                          | exact transitionLab_stem _ _ _ _ _
                                                                              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                          | exact sa_stem _ _ _
                                                                          | exact bridgeLab_stem _ _ _ _ _
                                                                          | exact tailEdge_stem _ _ _
                                                                          | exact tailFork_stem _ _
                                                                          | exact lowerStart_stem _ _ _
                                                                          | exact lowerEdge_stem _ _ _ _
                                                                          | exact westIn_stem _ _
                                                                          | exact westEdge_stem _ _ _
                                                                          | exact westArrive_stem _ _
                                                                          | exact upperStart_stem _ _
                                                                          | exact headEdge_stem _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact lo_stem _ _ _
                                        | exact shear_stem _ _
                                        | exact guideIn_stem _ _
                                        | exact guideEdge_stem _ _ _
                                        | exact guideFork_stem _ _
                                        | exact resetStart_stem _ _
                                        | exact nextLaunch_stem _ _
                                        | exact localLab_stem _ _ _ _
                                            (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                            (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                        | exact transitionLab_stem _ _ _ _ _
                                            (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                            (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                        | exact sa_stem _ _ _
                                        | exact bridgeLab_stem _ _ _ _ _
                                        | exact tailEdge_stem _ _ _
                                        | exact tailFork_stem _ _
                                        | exact lowerStart_stem _ _ _
                                        | exact lowerEdge_stem _ _ _ _
                                        | exact westIn_stem _ _
                                        | exact westEdge_stem _ _ _
                                        | exact westArrive_stem _ _
                                        | exact upperStart_stem _ _
                                        | exact headEdge_stem _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact transitionLab_stem _ _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | exact localLab_stem _ _ _ _
                                          (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                          (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                      | exact transitionLab_stem _ _ _ _ _
                                          (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                          (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | exact localLab_stem _ _ _ _
                                          (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                          (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                      | exact transitionLab_stem _ _ _ _ _
                                          (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                          (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact lo_stem _ _ _
                                    | exact shear_stem _ _
                                    | exact guideIn_stem _ _
                                    | exact guideEdge_stem _ _ _
                                    | exact guideFork_stem _ _
                                    | exact resetStart_stem _ _
                                    | exact nextLaunch_stem _ _
                                    | exact localLab_stem _ _ _ _
                                        (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                        (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                    | exact transitionLab_stem _ _ _ _ _
                                        (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                        (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                    | exact sa_stem _ _ _
                                    | exact bridgeLab_stem _ _ _ _ _
                                    | exact tailEdge_stem _ _ _
                                    | exact tailFork_stem _ _
                                    | exact lowerStart_stem _ _ _
                                    | exact lowerEdge_stem _ _ _ _
                                    | exact westIn_stem _ _
                                    | exact westEdge_stem _ _ _
                                    | exact westArrive_stem _ _
                                    | exact upperStart_stem _ _
                                    | exact headEdge_stem _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact transitionLab_stem _ _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact localLab_stem _ _ _ _
                                                                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             | exact transitionLab_stem _ _ _ _ _
                                                                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact localLab_stem _ _ _ _
                                                                                                  (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                  (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                              | exact transitionLab_stem _ _ _ _ _
                                                                                                  (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                                  (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact transitionLab_stem _ _ _ _ _
              (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
              (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact transitionLab_stem _ _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact transitionLab_stem _ _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact transitionLab_stem _ _ _ _ _
                                                 (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                 (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact lo_stem _ _ _
                                                                                     | exact shear_stem _ _
                                                                                     | exact guideIn_stem _ _
                                                                                     | exact guideEdge_stem _ _ _
                                                                                     | exact guideFork_stem _ _
                                                                                     | exact resetStart_stem _ _
                                                                                     | exact nextLaunch_stem _ _
                                                                                     | exact localLab_stem _ _ _ _
                                                                                         (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                         (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                     | exact transitionLab_stem _ _ _ _ _
                                                                                         (pre_northE (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                         (pre_northT (by unfold Tile.Construction.Passes.Delay.StemClash.northPorts; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdn Tile.Construction.Family.OwnedFamF.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))))
                                                                                     | exact sa_stem _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _
                                                                                     | exact tailEdge_stem _ _ _
                                                                                     | exact tailFork_stem _ _
                                                                                     | exact lowerStart_stem _ _ _
                                                                                     | exact lowerEdge_stem _ _ _ _
                                                                                     | exact westIn_stem _ _
                                                                                     | exact westEdge_stem _ _ _
                                                                                     | exact westArrive_stem _ _
                                                                                     | exact upperStart_stem _ _
                                                                                     | exact headEdge_stem _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems on every face.**  Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route) begins with a
literal separated from the heads `ln0H :: Hrest`. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end Tile.Construction.Family.OwnedFamF.FTdn



end

-- source: Tile.Construction.Family.OwnedFamF
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

set_option backward.isDefEq.respectTransparency false in
/-- **Every face label of `.f j` has a literal stem separated from `ln0H :: Hrest`.** -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index) (e : Direction 3)
    (l : String) (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FTrv.trv_stem k _ s hs
    · exact FTrv.delay_stem k _ a ha
    · exact FLft.lft_stem k _ s hs
    · exact FTdm.tdm_stem k _ s hs
    · exact FTdn.tdn_stem k _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j)) (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- **The v7g family `.f j` is free of the odd Q6SER heads `ln0H :: Hrest`.** -/
theorem f_free_proof (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.Free (Tile.Construction.Family.OwnedCore.HeadIn
        (Tile.Construction.Family.OwnedSplit.ln0H :: Tile.Construction.Family.OwnedSplit.Hrest))
      (Tile.Construction.Family.OwnedCore.Inv.family (.f j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact (f_label_stem j i d ℓ hℓ).not_headIn

end Tile.Construction.Family.OwnedFamF



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamF in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedSplit in
theorem solution :
    ∀ (j : Fin 4),
    Tile.Construction.Family.OwnedCore.Free (Tile.Construction.Family.OwnedCore.HeadIn
        (Tile.Construction.Family.OwnedSplit.ln0H :: Tile.Construction.Family.OwnedSplit.Hrest))
      (Tile.Construction.Family.OwnedCore.Inv.family (.f j)) :=
  @Tile.Construction.Family.OwnedFamF.f_free_proof
end
