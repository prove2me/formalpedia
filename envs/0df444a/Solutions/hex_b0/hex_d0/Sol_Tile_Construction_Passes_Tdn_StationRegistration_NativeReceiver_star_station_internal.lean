-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:25:44.447612+00:00
-- url     : https://prove2.me/submissions/7269dd22-4906-447a-b0a7-9c779d7ad84f

import Theorems.hex_82.hex_99.Thm_Tile_Construction_Travel_TrvComponentOrient_trv_oriented
import Theorems.hex_29.hex_0f.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_safe
import Theorems.hex_12.hex_fc.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_query_head
import Theorems.hex_e6.hex_4f.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdn_no_tilde
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn
import Theorems.hex_60.hex_08.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_seed_face_ne
import Theorems.hex_55.hex_5b.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_Z10B_installed
import Theorems.hex_e8.hex_75.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_regular_free
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_9c.hex_f1.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvCopy_unpaint
import Theorems.hex_c8.hex_11.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_query_ne_reset
import Theorems.hex_a8.hex_54.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLift_unpaint
import Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_dd.hex_3e.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_component_station_internal
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_12.hex_63.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_28.hex_82.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_internal_ne_lo3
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
import Init.Core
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Lean
import Mathlib.Data.List.Infix
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.GetElem
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Vector.Basic
import Init.Ext
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.CoeSort
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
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
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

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

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Passes.Tdn.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

theorem guideFamily_stock :
    guideFamily.stock = Finset.univ.biUnion fun q : Params =>
      Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.stock.image
        (GlueLift.liftTile (guideRelabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)
    Tile.Construction.Passes.Tdm.GuideFamily.baseFamily

end Tile.Construction.Passes.Tdn.GuideFork



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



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

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A generated face of frame `j` is the frame label of a face of a source-union tile. -/
theorem family_face (j : Fin 4) (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen
        i e = some l) :
    ∃ t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock, ∃ d : Direction 3, ∃ ℓ : String,
      t d = some ℓ ∧ l = Tile.Construction.Frames.Frozen.label j ℓ := by
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase i, _, ℓ, hℓ, rfl⟩

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- **The seam label is in the class.** -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    P5Cls (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  change P5Cls ((Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ++
    Tile.Construction.Frames.Frozen.suffix 2)
  exact ((resetTerminal_headIn p).append _).append _

end Tile.Construction.FrameZero.ProbeTailOwnClass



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

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

/-- **TRAVEL → TDN, spelled**: the keys `tdn0/1/3` launch the TDN passes
`1, 4, 10` at the opposite parity (`TravelTdnJoint`'s `jOf = ![0,3,9]`,
zero-based). -/
theorem route_launch_tdn (p : Parity) :
    nextLaunch p .tdn0 = tdnLaunch p.flip 1 ∧ nextLaunch p .tdn1 = tdnLaunch p.flip 4 ∧
      nextLaunch p .tdn3 = tdnLaunch p.flip 10 := ⟨rfl, rfl, rfl⟩

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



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

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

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

/-- **The TRAVEL launch label is the TDN launch label**, every pass. -/
theorem tdnLaunch_eq_lo (q : Tile.Construction.Travel.J.Parity) (j : Pass) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch q (j.val + 1) =
        Tile.Construction.Passes.Tdn.Core.lo j (parB q) 3 := by
  cases q <;> fin_cases j <;> decide

/-- **TRAVEL → TDN, labels**: the three TDN keys of a TRAVEL route launch the
structural TDN passes 1, 4, 10 (index `0, 3, 9`) at the opposite parity, with
exactly the spelled `zm` input of the first station's reader LU. -/
theorem trv_tdn_launch_struct (q : Tile.Construction.Travel.J.Parity) :
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn0 =
        spellG (.rdr 0 (parB q.flip) (.lo false 3)) ∧
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn1 =
        spellG (.rdr 3 (parB q.flip) (.lo false 3)) ∧
    Tile.Construction.Travel.TrvRoute.nextLaunch q .tdn3 =
        spellG (.rdr 9 (parB q.flip) (.lo false 3)) := by
  obtain ⟨h0, h1, h3⟩ := Tile.Construction.Travel.J.route_launch_tdn q
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact tdnLaunch_eq_lo q.flip 0
  · rw [h1]; exact tdnLaunch_eq_lo q.flip 3
  · rw [h3]; exact tdnLaunch_eq_lo q.flip 9

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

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

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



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

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- Every TRAVEL launch starts `c43-r1-north`. -/
theorem trv_launch_prefix (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ rest : List Char, (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList =
      'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'n' :: rest := by
  cases k <;>
  (dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch, Tile.Construction.Travel.TrvRoute.trvLaunch, Tile.Construction.Travel.TrvRoute.delayLaunch, Tile.Construction.Travel.TrvRoute.tdmLaunch, Tile.Construction.Travel.TrvRoute.tdnLaunch, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Passes.Delay.NorthSpelling.spell, Tile.Construction.Passes.Delay.NorthSpelling.portSpell, Tile.Construction.Passes.Delay.NorthSpelling.northBase, Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab, Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.Core.modeSpell] at ⊢) <;> simp []

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

theorem name_head (x : State) : ∃ rest,
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

end Tile.Construction.Passes.Delay.DepositOldBoundary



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

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

theorem tdn_station_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.Station.shearedStationFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ ht))

theorem tdn_guide_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.guideFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ht))

theorem tdn_fork_summand {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdn.GuideFork.forkFamily.stock) :
    t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)

theorem tdn_outerBase_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.Station.nativeStation j p b) :
    (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have hmove : Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m ∈
      Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b :=
    List.mem_map_of_mem hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmove
  have hbase : (Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m).2 ∈
      Tile.Construction.Passes.Tdn.Station.stationBaseFamily.stock :=
    Tile.Construction.Family.Family.mem_stock.mpr
      ⟨⟨((j, p), b), i⟩, congrArg Prod.snd hi⟩
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _ hbase

theorem tdn_bridge_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdn.Station.bridgeTile j p b c k ∈
      Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  apply tdn_station_summand
  rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Family.Family.mem_stock.mpr ⟨(((j, p), b), c, k), rfl⟩)

theorem tdn_srcOrdered_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hm
  have hb := tdn_outerBase_mem j p b v hv
  dsimp only at hm
  split_ifs at hm with hN hR
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .north k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .north k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · rcases List.mem_append.mp hm with hm | hm
    · change m ∈ List.ofFn (fun k : Fin 7 =>
        (Tile.Checker.TreeStock.pos
          (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
          Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .returning k)) at hm
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
      exact tdn_bridge_mem j p b .returning k
    · have h := List.mem_singleton.mp hm
      subst m
      exact hb
  · have h := List.mem_singleton.mp hm
    subst m
    exact hb

theorem tdn_srcGuide_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  apply tdn_guide_summand
  rw [Tile.Construction.Passes.Tdn.GuideFork.guideFamily_stock]
  refine Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr
    ⟨Tile.Construction.Passes.Tdm.GuideFamily.baseTile i,
      Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩, rfl⟩

theorem tdn_srcStation_mem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (hm : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcStation j p b) :
    m.2 ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  have h : m ∈ Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation j p b ∨
      m ∈ Tile.Construction.Passes.Tdn.StructJ.srcGuide j p ∨
      m = (Tile.Checker.TreeStock.pos 31 1 0,
        Tile.Construction.Passes.Tdn.GuideFork.forkTile j p) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.srcStation, List.mem_append,
      List.mem_singleton, or_assoc] using hm
  rcases h with ho | hg | rfl
  · exact tdn_srcOrdered_mem j p b m ho
  · exact tdn_srcGuide_mem j p m hg
  · exact tdn_fork_summand
      (Tile.Construction.Family.Family.mem_stock.mpr ⟨(j, p), rfl⟩)

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

theorem launch_c7 (p : Parity) (k : Key) : Char7 'n'
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) :=
  Tile.Construction.Passes.Delay.SpellFaithful2.trv_launch_prefix p k

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem modeD_notBr : NotBr "D" ∧ ("D" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem modeT_notBr : NotBr "T" ∧ ("T" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem tildeD_notBr : NotBr "~D" ∧ ("~D" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem tildeT_notBr : NotBr "~T" ∧ ("~T" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem delayLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.delayLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeD_notBr.1
    · exact modeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeT_notBr.1
    · exact modeT_notBr.2

theorem tdmLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.tdmLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeD_notBr.1
    · exact tildeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeT_notBr.1
    · exact tildeT_notBr.2

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr notBr_append)

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Passes.Lift.Lft1LabelDir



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

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

end Tile.Construction.Passes.Tdn.StationOrient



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

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Passes.Tdm.StationHeadGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationHeadGrammar

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Delay.StemClash (northBase northPorts)

/-- Separation from the character lists of `H` is separation from `H`. -/
theorem sep_of_sepL {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {p : String} (hp : SepL HL p) : Sep p H := by
  intro h hh
  exact hp h.toList (hH ▸ List.mem_map_of_mem (f := String.toList) hh)

theorem sepL_of_sep {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {p : String} (hp : Sep p H) : SepL HL p := by
  intro h hh
  rw [← hH] at hh
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
  exact hp q hq

end Tile.Construction.Passes.Tdm.StationHeadGrammar



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp shearN_form CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem spellN_endsBr (j : Pass) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    EndsBr (spellN j p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | guide g =>
    cases g <;>
    · dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      apply endsBr_append; exact endsBr_br
  | reset =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | bridge k o =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.bridgeLab]
    apply endsBr_append; exact endsBr_brbr
  | _ =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab]
    apply endsBr_append; exact endsBr_brbr

theorem station_endsBr (γ : GLab) (hγ : CanonN γ = true) : EndsBr (spellG γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p false l hm
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p b l hm

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_name_hasL (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList ∨
      (Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym ∧ ∃ p s,
        Tile.Construction.Passes.Lift.Lift1J.spellG γ =
            Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem avoidsLV_append (s t : String) :
    AvoidsLV (s ++ t) ↔ AvoidsLV s ∧ AvoidsLV t := by
  simp only [AvoidsLV, String.toList_append, List.mem_append, not_or]
  constructor
  · rintro ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩
    exact ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
  · rintro ⟨⟨hLs, hVs⟩, ⟨hLt, hVt⟩⟩
    exact ⟨⟨hLs, hLt⟩, ⟨hVs, hVt⟩⟩

theorem nat_avoidsLV (n : Nat) : AvoidsLV (toString n) := by
  constructor
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
    simp at hh
  · intro h
    have hh := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'V' (by simpa using h)
    simp at hh

theorem tdn_par_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.parityName p) := by
  cases p <;> decide

theorem tdn_bit_avoids (b : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.bitName b) := by
  cases b <;> decide

theorem tdn_pass_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.passName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  simp only [avoidsLV_append, nat_avoidsLV, and_true]
  decide

theorem tdn_state_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.stateName j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_pass_avoids, true_and, and_true]
  decide

theorem tdn_key_avoids (j : Pass) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.keyName j) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.keyName]
  split
  · simp only [avoidsLV_append, nat_avoidsLV, and_true]
    decide
  · decide

theorem store_edge_avoids (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    AvoidsLV (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by
  cases e <;> decide

theorem inout_avoids (b : Bool) :
    AvoidsLV (if b then "out" else "in") := by
  cases b <;> decide

theorem first_middle_avoids (b : Bool) :
    AvoidsLV (if b then "first" else "middle") := by
  cases b <;> decide

theorem tdn_lo_avoids (j : Pass) (p : Bool) (n : Nat) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.lo j p n) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, tdn_state_avoids, nat_avoidsLV,
    true_and, and_true]
  decide

theorem tdn_q6_avoids (p : Bool) : AvoidsLV (Tile.Construction.Passes.Tdn.Core.q6serLaunch p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
  simp only [avoidsLV_append, tdn_par_avoids, true_and, and_true]
  decide

theorem tdn_next_avoids (j : Pass) (p : Bool) :
    AvoidsLV (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch]
  split
  · exact tdn_lo_avoids _ _ _
  · exact tdn_q6_avoids _

theorem tdn_base_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellBase j p b l) := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
      Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
          Tile.Construction.Passes.Tdn.Core.guideFork,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab,
          Tile.Construction.Passes.Tdn.Station.transitionFields,
      Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab,
          Tile.Construction.Passes.Tdn.Station.rawLab]) <;>
    (try simp only [List.cons_append, List.nil_append,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
      Tile.Construction.Probe.SpellFaithful3.intercalate7, avoidsLV_append,
      tdn_par_avoids, tdn_state_avoids, tdn_pass_avoids, tdn_key_avoids,
      tdn_bit_avoids, nat_avoidsLV, store_edge_avoids, inout_avoids,
      true_and, and_true]) <;>
    decide

theorem tdn_spellN_avoids (j : Pass) (p b : Bool) (l : LL) :
    AvoidsLV (Tile.Construction.Passes.Tdn.StructJ.spellN j p b l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.StructJ.spellN,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ => exact tdn_base_avoids j p b _

theorem tdn_spellT_avoids (j : Pass) (p : Bool) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    AvoidsLV (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) := by
  induction l with
  | shear l n ih =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [avoidsLV_append, ih, nat_avoidsLV, true_and, and_true]
    decide
  | launch => exact tdn_next_avoids j p
  | missing => change AvoidsLV "<missing-crossing>"; decide
  | _ =>
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
        Tile.Construction.Passes.Tdn.Core.resetStart,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
      avoidsLV_append, tdn_par_avoids, tdn_key_avoids, nat_avoidsLV,
      first_middle_avoids, true_and, and_true]
    decide

theorem recvTdn_avoids {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d) : AvoidsLV L := by
  rcases h with ⟨γ, hγ, rfl, hd⟩ | ⟨j, p, en, hen, rfl, hd⟩
  · cases γ <;> exact tdn_spellN_avoids _ _ _ _
  · exact tdn_spellT_avoids _ _ _

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 launch_c7 port_keyed delayLaunch_notBr tdmLaunch_notBr)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

theorem trv_name_hasV (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_name_head s
  rw [hr]
  simp

theorem trv_private_name_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.sourceStateName p s).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [String.toList_append, List.mem_append,
    trv_name_hasV, or_true]

theorem trv_tuple_hasV (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.transitionTuple tr).toList := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  simp only [String.toList_append, List.mem_append,
    trv_private_name_hasV, or_true, true_or]

theorem trv_north_hasV (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase] <;>
    simp only [String.toList_append, List.mem_append,
      trv_private_name_hasV, trv_tuple_hasV, or_true, true_or]

theorem trv_guide_hasV (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'V' ∈ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  cases g <;>
    dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;>
    simp only [String.toList_append, List.mem_append,
      trv_name_hasV, or_true, true_or]

theorem trv_key_hasV (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  rw [hr]
  simp

theorem trv_keyed_hasV (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.keyed k base).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.keyed]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true]

/-- This includes all raw route constructors; only launch has the north head. -/
theorem tdn_route_north_is_launch (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (h : Char7 'n' (Tile.Construction.Passes.Tdn.RouteJ.spellT j p l)) : l = .launch := by
  cases l <;> first
  | rfl
  | (
    obtain ⟨rest, h⟩ := h
    dsimp only [Tile.Construction.Passes.Tdn.RouteJ.spellT,
      Tile.Construction.Passes.Tdn.Core.resetStart, Tile.Construction.Passes.Tdn.Core.shearSpelling,
      Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
      Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
      Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
      Tile.Construction.Passes.Tdn.Route.keyed] at h
    simp at h)

/-- Both original nextLaunch branches, including final Q6SER, end in brackets. -/
theorem tdn_nextLaunch_endsBr (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr
  · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
      Tile.Construction.Passes.Tdn.Core.northBase]
    apply endsBr_append
    exact endsBr_brbr

theorem tdn_north_endsBr {L : String} {d : Direction 3}
    (h : RecvTdn L d) (hn : Char7 'n' L) : EndsBr L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.station_endsBr γ hγ
  · have hl := tdn_route_north_is_launch j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hn
    rw [hl]
    exact tdn_nextLaunch_endsBr j p

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp shearN_form)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | guide g => cases g <;> exact modeSpell_fs μ _
  | _ => exact modeSpell_fs μ _

theorem spellGM_fs (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) :
    FrameSafe (spellGM jm μ γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p false l hm
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p b l hm

theorem route_fs (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : Shallow l) :
    FrameSafe (spellTM jr ν p l) := by
  cases l with
  | missing => exact (hl : False).elim
  | shear a k =>
      left
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch jr ν p)
        dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
        rw [dif_pos hj]
        exact modeSpell_fs ν _
      · rw [final_launch jr ν p hj]
        exact mode_suffix_fs ν _
  | _ => exact modeSpell_fs ν _

theorem recvTdm_safe : Safe RecvTdm := by
  rintro L d (⟨jm, μ, γ, hγ, rfl, -⟩ | ⟨jr, ν, p, en, hen, rfl, -⟩)
  · exact spellGM_fs jm μ γ hγ
  · exact route_fs jr ν p _ (inLab_shallow en hen)

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdm.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL sep_of_sepL sepL_of_sep StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN shearN_form)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

theorem received_face {R : String → Direction 3 → Prop}
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : Tile.Construction.Family.FOrientCore.OrientedBy R t i)
    (e : Direction 3) (l : String) (face : t e = some l) : ∃ d, R l d := by
  by_cases input : e = i
  · exact ⟨i,oriented.1 l (input ▸ face)⟩
  · exact ⟨e.opposite,oriented.2 e l face input⟩

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

theorem plain_component_stock (F : Tile.Construction.Family.Family String) (j : Fin 4) :
    (((F.lift (Tile.Construction.Family.FrameAction.tag0 String)).frame
        (Tile.Construction.Family.FrameAction.standard String) j).lift
      Tile.Construction.Family.F0TaggedCore.render).stock =
          F.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
      Tile.Construction.Family.Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN allShapesN)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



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

theorem query_receives (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn (spellN j p b (inLab en)) en.ind := by
  exact Or.inl ⟨tag j p b (inLab en), input_canon j p b en hen,
    Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b (inLab en),
    (recv_in j p b (allShapesN p b) en hen).2⟩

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

theorem heads_toList : heads.map String.toList = headsL := by decide +kernel

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL sep_of_sepL sepL_of_sep)

theorem probe_sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, Sep p heads := by
  (open Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
      exact Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl
          (by decide +kernel)))

theorem input_not_tagged_reset (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    ∀ j' p', tag j p b (inLab en) ≠ .rdr j' p' .reset := by
  intro j' p' equal
  have nr := input_not_reset p b en hen
  cases label : inLab en <;> simp_all [tag]

theorem Away.literal {l : String} (h : SepL headsL l) : Away l :=
  ⟨l,"",h,(String.append_empty).symm⟩

theorem Away.append {l : String} (h : Away l) (x : String) : Away (l ++ x) := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact ⟨p,rest ++ x,hp,String.append_assoc⟩

theorem Away.outside {l : String} (h : Away l) : ¬ Ns l := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact not_headIn_of_sep (sep_of_sepL heads_toList hp)

theorem Away.of_head {H : List String} {l : String}
    (sep : ∀ p ∈ H, Sep p heads) (h : HeadIn H l) : Away l := by
  obtain ⟨p,hp,hpre⟩ := h
  obtain ⟨tail,htail⟩ := hpre
  exact ⟨p,String.ofList tail,sepL_of_sep heads_toList (sep p hp),
    by apply String.toList_injective; simpa using htail.symm⟩

theorem faceAway_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ e l, t e = some l → Away l) : FaceAway F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

namespace Z10B

theorem leg (l : Tile.Construction.Labels.LegSource.Label) :
    Away (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    dsimp only [Tile.Construction.Labels.LegSource.spell] <;>
    repeat (first | exact Away.literal (by decide) | apply Away.append)

theorem root : Away Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  repeat (first | exact Away.literal (by decide) | apply Away.append)

theorem seed : FaceAway Tile.Construction.FrameZero.Seed.family := by
  apply faceAway_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) : Away l := by
    obtain ⟨m,rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

end Z10B

end StationNamespace

namespace SourceAlphabet

theorem noT_append {a b : String} (ha : NoT a) (hb : NoT b) : NoT (a ++ b) := by
  simpa only [NoT, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem noT_ite (P : Prop) [Decidable P] {a b : String}
    (ha : NoT a) (hb : NoT b) : NoT (if P then a else b) := by
  split_ifs <;> assumption

theorem noT_nat (n : Nat) : NoT (toString n) := by
  intro h
  have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'T' (by simpa using h)
  exact (by decide : ('T' : Char).isDigit ≠ true) digit

theorem noT_bits (bs : List Bool) : NoT (Tile.Construction.Prefix.State.bitsCode bs) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> exact noT_append (by decide) ih

theorem q6_name (s : Tile.Construction.Prefix.State.State) :
    NoT (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName] <;> repeat ((
                                                                                    first
                                                                                        | with_reducible_and_instances
                                                                                            apply
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                                                                                        | with_reducible
                                                                                            exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                                                                                        | with_reducible
                                                                                            apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                                                                                        | with_reducible
                                                                                            exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                                                                                        | with_reducible
                                                                                            exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                                                                                _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                                                                                _ _ _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                                                                                _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                                                                                _ _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                                                                                _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                                                                                _ _ _
                                                                                        | with_reducible
                                                                                            exact
                                                                                              Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                                                                                        | (unfold
                                                                                            Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_name (s : Tile.Construction.Prefix.ProbeState.State) :
    NoT (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName,
    Tile.Construction.Prefix.ProbeState.boolCode] <;> repeat ((
                                                                 first
                                                                     | with_reducible_and_instances
                                                                         apply
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                                                                     | with_reducible
                                                                         exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                                                                     | with_reducible
                                                                         apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                                                                     | with_reducible
                                                                         exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                                                                     | with_reducible
                                                                         exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                                                             _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                                                             _ _ _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                                                             _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                                                             _ _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                                                             _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                                                             _ _ _
                                                                     | with_reducible
                                                                         exact
                                                                           Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                                                                     | (unfold
                                                                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem q6_parity (p : Bool) : NoT (Tile.Construction.Prefix.Spelling.paritySpell p) := by
  cases p <;> decide

theorem q6_bit (p : Bool) : NoT (Tile.Construction.Prefix.Spelling.bitSpell p) := by
  cases p <;> decide

theorem q6_state (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoT (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  exact noT_append (noT_append (q6_parity p) (by decide)) (q6_name s)

theorem q6_transition (tr : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoT (Tile.Construction.Prefix.Spelling.transitionSpell tr) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                 | with_reducible
                     apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                         _ _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                         _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                         _ _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                 | (unfold
                     Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem q6_store (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoT (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by cases e <;> decide

theorem q6_north (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoT (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem q6_guide (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoT (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem q6_reset (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoT (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem q6_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoT (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  induction l with
  | downDown l ih => exact noT_append (noT_append (by decide) ih) (by decide)
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    repeat ((
               first
                   | with_reducible_and_instances
                       apply
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                   | with_reducible
                       apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                           _ _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                           _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                           _ _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                   | (unfold
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_parity (p : Bool) : NoT (Tile.Construction.Prefix.ProbeReader.paritySpell
    p) := by
  cases p <;> decide

theorem probe_bit (p : Bool) : NoT (Tile.Construction.Prefix.ProbeReader.bitSpell p) := by
  cases p <;> decide

theorem probe_state (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoT (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  exact noT_append (noT_append (probe_parity p) (by decide)) (probe_name s)

theorem probe_transition (tr : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoT (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell]
  repeat ((
             first
                 | with_reducible_and_instances
                     apply
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                 | with_reducible
                     apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                 | with_reducible
                     exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                         _ _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                         _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                         _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                         _ _ _
                 | with_reducible
                     exact
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                 | (unfold
                     Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_north (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoT (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))
  all_goals cases ‹Tile.Construction.Prefix.ProbeReader.StoreEdge› <;> decide

theorem probe_guide (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoT (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_reset (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoT (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_label (l : Tile.Construction.Prefix.ProbeReader.Label) :
    NoT (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
  all_goals repeat ((
                       first
                           | with_reducible_and_instances
                               apply
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                           | with_reducible
                               apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                           | with_reducible
                               exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                   _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                   _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                   _ _ _
                           | with_reducible
                               exact
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                           | (unfold
                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem even_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoT (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn => decide
  case backwriteResume => decide
  all_goals exact q6_label _

theorem even_edge (n : Nat) : NoT (Tile.Construction.Prefix.EvenStation.backwriteEdge n) :=
  noT_append (noT_append (by decide) (noT_nat n)) (by decide)

theorem even_piece (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a
  · obtain ⟨i,_,he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases NoT
      (even_label .backwriteIn) (even_label .backwriteResume) even_edge i e l hl
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a

theorem even_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have member : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact even_piece i.1.1 i.1.2 cell.1 cell.2 member e l hl

theorem probe_station (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) e =
      some l at hl
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ hl with plain | ⟨a,plain,rfl⟩
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact probe_label g
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact noT_append (probe_label g) (by decide)

theorem probe_reset_port (g : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoT (Tile.Construction.Prefix.ProbeResetLN.spell g) := by
  cases g with
  | launch p => exact probe_label _
  | edge p ph n =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem]
    all_goals repeat ((
                         first
                             | with_reducible_and_instances
                                 apply
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                             | with_reducible
                                 exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                             | with_reducible
                                 apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                             | with_reducible
                                 exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                             | with_reducible
                                 exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                     _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                     _ _ _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                     _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                     _ _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                     _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                     _ _ _
                             | with_reducible
                                 exact
                                   Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                             | (unfold
                                 Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    repeat ((
               first
                   | with_reducible_and_instances
                       apply
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                   | with_reducible
                       apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                   | with_reducible
                       exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                           _ _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                           _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                           _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                           _ _ _
                   | with_reducible
                       exact
                         Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                   | (unfold
                       Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide)))

theorem probe_reset_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,_,rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r e).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact probe_reset_port g

theorem seal_port (g : Tile.Construction.Prefix.SealLN.Port) :
    NoT (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell g) := by
  cases g with
  | launch => exact probe_label _
  | edge ph n =>
    change NoT ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString n ++ "]]")
    have phase : NoT (Tile.Construction.Prefix.SealLN.phaseName ph) := by cases ph <;> decide
    repeat (first | assumption | ((
                                     first
                                         | with_reducible_and_instances
                                             apply
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_append
                                         | with_reducible
                                             exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat _
                                         | with_reducible
                                             apply @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_ite
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits _
                                         | with_reducible
                                             exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity _
                                         | with_reducible
                                             exact Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state _ _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition
                                                 _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
                                                 _ _ _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity
                                                 _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state
                                                 _ _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition
                                                 _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
                                                 _ _ _
                                         | with_reducible
                                             exact
                                               Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset _
                                         | (unfold
                                             Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.NoT; decide))))
  | _ => decide

theorem seal_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact seal_port g

theorem q6e_base (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact even_family t ht e l hl
  · exact seal_family t ht e l hl
  · exact probe_station t ht e l hl
  · exact probe_reset_family t ht e l hl

theorem frame {s : String} (h : NoT s) (f : Fin 4) :
    NoT (Tile.Construction.Frames.Frozen.label f s) := by
  apply noT_append h
  dsimp only [Tile.Construction.Frames.Frozen.suffix]
  split_ifs
  · decide
  · exact noT_append (by decide) (noT_nat f.val)

theorem q6e_family (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily f).stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨a,ha,d,x,hx,rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face f i e l hl
  exact frame (q6e_base a ha d x hx) f

end SourceAlphabet

theorem tdn_pass_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    'T' ∈ (Tile.Construction.Passes.Tdn.Core.passName j).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  rw [String.toList_append, List.mem_append]
  exact Or.inl (by decide)

theorem tdn_state_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    'T' ∈ (Tile.Construction.Passes.Tdn.Core.stateName j p).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [String.toList_append, List.mem_append, tdn_pass_hasT, or_true]

theorem ordinary_hasT (g : GLab) (canonical : CanonN g = true)
    (ordinary : Tile.Construction.Probe.SpellFaithful3.NSN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases g with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
    all_goals try exact (notReset _ _ rfl).elim
    all_goals try (simp only [Tile.Construction.Probe.SpellFaithful3.NSN]
                    at ordinary; contradiction)
    all_goals try (simp only [CanonN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
      Tile.Construction.Passes.Lift.Lift1J.isCur] at canonical; contradiction)
    all_goals
      dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
        Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
        Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.baseLab,
        Tile.Construction.Passes.Tdn.Station.rawLab, Tile.Construction.Passes.Tdn.Station.bridgeLab,
        Tile.Construction.Passes.Tdn.Station.sa, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      simp only
          [List.cons_append, List.nil_append,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            Tile.Construction.Probe.SpellFaithful3.intercalate5,
        Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7,
        String.toList_append, List.mem_append, tdn_pass_hasT, tdn_state_hasT,
        or_true, true_or]

theorem canonical_hasT (g : GLab) (canonical : CanonN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases ordinary : Tile.Construction.Probe.SpellFaithful3.NSN g with
  | true => exact ordinary_hasT g canonical ordinary notReset
  | false =>
    obtain ⟨j,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form ordinary
    have base : CanonN (.prv j p b l) = true ∧
        Tile.Construction.Probe.SpellFaithful3.NSN (.prv j p b l) = true := by
      cases l <;> simp_all [CanonN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
          Tile.Construction.Probe.SpellFaithful3.NSN]
    have ht := ordinary_hasT (.prv j p b l) base.1 base.2 (by intro j' p' h; cases h)
    change 'T' ∈ (Tile.Construction.Passes.Tdn.Core.shearSpelling (spellN j p b l) n).toList
    change 'T' ∈ (spellN j p b l).toList at ht
    dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [String.toList_append, List.mem_append, ht, or_true, true_or]

theorem query_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    'T' ∈ (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))).toList := by
  have ht := canonical_hasT _ (input_canon j p b en hen)
    (StationNamespace.input_not_tagged_reset j p b en hen)
  rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag] at ht
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append, List.mem_append]
  exact Or.inl ht

theorem nonF_face_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ r, fam ≠ .f r)
    (t : PhysicalTile 3 String) (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  by_cases even : ∃ r, fam = .q6e r
  · obtain ⟨r,rfl⟩ := even
    exact SourceAlphabet.q6e_family r t ht e _ face (query_hasT j p b en hen f)
  by_cases z : ∃ r, fam = .z10b r
  · obtain ⟨r,rfl⟩ := z
    exact StationNamespace.Z10B.installed r t ht e _ face
      (StationNamespace.query_head j p b en hen f)
  by_cases seed : fam = .seed
  · subst fam
    exact seed_face_ne t ht j p b en hen internal f e face
  exact StationNamespace.regular_free fam nonF
    (by intro r h; exact even ⟨r,h⟩) (by intro r h; exact z ⟨r,h⟩) seed
    t ht e _ face (StationNamespace.query_head j p b en hen f)

open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver (received_face plain_component_stock)

theorem unpaintChars_fixed (xs : List Char)
    (noL : 'L' ∉ xs) (noV : 'V' ∉ xs) (noMode : '~' ∉ xs) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars xs = xs := by
  revert noL noV noMode
  induction xs with
  | nil => intro _ _ _; rw [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars.eq_def]
  | cons c cs ih =>
    intro noL noV noMode
    have cL : c ≠ 'L' := by intro h; subst c; exact noL (List.mem_cons_self ..)
    have cMode : c ≠ '~' := by intro h; subst c; exact noMode (List.mem_cons_self ..)
    have tailL : 'L' ∉ cs := fun h => noL (List.mem_cons_of_mem _ h)
    have tailV : 'V' ∉ cs := fun h => noV (List.mem_cons_of_mem _ h)
    have tailMode : '~' ∉ cs := fun h => noMode (List.mem_cons_of_mem _ h)
    have fixed := ih tailL tailV tailMode
    rw [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars.eq_def]
    simp only [if_neg cL]
    by_cases cT : c = 'T'
    · subst c
      simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
      split
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact congrArg (List.cons 'T') fixed
    · simp only [if_neg cT, if_neg cMode, fixed]

theorem query_unpaint (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint (spellN j p b (inLab en)) =
      spellN j p b (inLab en) := by
  have query := query_receives j p b en hen
  have clean := Tile.Construction.Family.FReceivingCompat.recvTdn_avoids query
  unfold Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
  rw [unpaintChars_fixed _ clean.1 clean.2 (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
      query)]
  exact String.ofList_toList

theorem reset_association (par token : String) :
    "c43-r1-reset-start[" ++ par ++ "," ++ token ++ "]" =
      "c43-r1-reset-start[" ++ (par ++ "," ++ token ++ "]") := by
  simp only [String.append_assoc]

theorem lft_receiver_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (d : Direction 3) :
    ¬ Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft (spellN j p b (inLab en)) d := by
  intro receiving
  have old := receiving.elim Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint
    Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_unpaint
  rw [query_unpaint j p b en hen] at old
  have clean := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids
      (query_receives j p b en hen)).1
  rcases old with ⟨g,hg,labels,_⟩ | ⟨q,k,l,hl,labels,_⟩
  · rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker g hg with marker | ⟨_,q,s,
      reset⟩
    · exact clean (labels ▸ marker)
    · apply StationNamespace.query_ne_reset j p b en hen
        (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell q ++ "," ++
            Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (reset.trans
        (reset_association (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell q)
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s)))
  · exact clean (labels ▸ Tile.Construction.Family.FReceivingCompat.lft_route_hasL q k l hl)

theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe a d receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact lft_receiver_ne j p b en hen d receiving

theorem tdm_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe a d receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde (query_receives j p b en hen)
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde receiving)

theorem trv_launch_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (q : Tile.Construction.Travel.J.Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.J.portSpell q k .launch ≠ spellN j p b (inLab en) := by
  intro labels
  have query := query_receives j p b en hen
  have receiving : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (Tile.Construction.Travel.J.portSpell q k .launch) en.ind :=
    labels.symm ▸ query
  have clean := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids receiving).2
  have ending := Tile.Construction.Family.FReceivingCompat.tdn_north_endsBr receiving
    (Tile.Construction.Travel.TrvLabelDir.launch_c7 q k)
  cases k with
  | contD | nextD =>
    exact clean (Tile.Construction.Family.FReceivingCompat.trv_north_hasV
      (.lo q.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))
  | contT | nextT =>
    exact clean (Tile.Construction.Family.FReceivingCompat.trv_north_hasV
      (.lo q.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))
  | delayD => exact Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr q.flip .D ending
  | delayT => exact Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr q.flip .T ending
  | tdmD => exact Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr q.flip .D ending
  | tdmT => exact Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr q.flip .T ending
  | tdn0 =>
    apply internal_ne_lo3 j p b en hen internal 0 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).1
  | tdn1 =>
    apply internal_ne_lo3 j p b en hen internal 3 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).2.1
  | tdn3 =>
    apply internal_ne_lo3 j p b en hen internal 9 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).2.2

theorem trv_receiver_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (d : Direction 3) :
    ¬ Tile.Construction.Travel.TrvLabelDir.RecvDir (spellN j p b (inLab en)) d := by
  intro receiving
  have noV := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids
      (query_receives j p b en hen)).2
  rcases receiving with ⟨g,hg,labels,_⟩ | ⟨q,k,port,labels,_⟩ | ⟨q,k,labels,_⟩
  · rcases Tile.Construction.Travel.TrvLabelDir.station_class g hg with
      ⟨north,equal⟩ | ⟨q,s,guide,equal⟩ | ⟨_,q,s,equal⟩
    · exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_north_hasV
        north)
    · exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_guide_hasV q s
        guide)
    · apply StationNamespace.query_ne_reset j p b en hen
        (Tile.Construction.Travel.TrvSpelling.paritySpell q ++ "," ++
            Tile.Construction.Travel.TrvSpelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (equal.trans
        (reset_association (Tile.Construction.Travel.TrvSpelling.paritySpell q)
          (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s)))
  · by_cases launch : port = .launch
    · subst port
      exact trv_launch_ne j p b en hen internal q k labels
    · obtain ⟨base,equal⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed q k port launch
      exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k
          base)
  · apply noV
    rw [← labels]
    dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
    simp only [String.toList_append, List.mem_append,
      Tile.Construction.Family.FReceivingCompat.trv_key_hasV, or_true, true_or]

theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Travel.TrvComponentOrient.trv_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact trv_receiver_ne j p b en hen internal d receiving

namespace DelayFields

theorem frame_no (c : Char) (hc : c ≠ '@' ∧ c ≠ 'F' ∧ c.isDigit ≠ true)
    (s : String) (hs : c ∉ s.toList) (f : Fin 4) :
    c ∉ (Tile.Construction.Frames.Frozen.label f s).toList := by
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append]
  simp only [List.mem_append, not_or]
  refine ⟨hs,?_⟩
  dsimp only [Tile.Construction.Frames.Frozen.suffix]
  split
  · simp
  · simp only [String.toList_append, List.mem_append, not_or]
    refine ⟨by simpa using And.intro hc.1 hc.2.1,?_⟩
    intro present
    exact hc.2.2 (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val c
        (by simpa using present))

theorem boundary_frame (g : Tile.Construction.Passes.Delay.Core.Label) (r : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r =
      Tile.Construction.Frames.Frozen.label ((Tile.Construction.Family.F0DelayTagged.taggedSpell
          g).2 + r)
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd, Equiv.coe_fn_mk]
  dsimp only [Tile.Construction.Family.F0DelayTagged.render, Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp only [String.append_empty, String.append_assoc]

theorem char_left {c : Char} {a : String} (h : c ∈ a.toList) (b : String) :
    c ∈ (a ++ b).toList := by
  rw [String.toList_append]
  exact List.mem_append_left _ h

theorem char_right (a : String) {c : Char} {b : String} (h : c ∈ b.toList) :
    c ∈ (a ++ b).toList := by
  rw [String.toList_append]
  exact List.mem_append_right _ h

theorem mode_marker (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList :=
  char_left (char_right a (by decide)) b

theorem keyed_marker (a b : String) : '~' ∈ (a ++ "~" ++ b).toList :=
  char_left (char_right a (by decide)) b

theorem source_marker (g : Tile.Construction.Passes.Delay.Core.Label) :
    '~' ∈ (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1.toList ∨
    'V' ∈ (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1.toList ∨
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 = "UNUSED-EXCURSION-LABEL" := by
  cases g with
  | north mu port =>
    left
    simp [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.spell, String.toList_append]
  | guide mu p state port =>
    left
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals exact mode_marker _ _
  | excursion => exact Or.inr (Or.inr rfl)
  | resetStart mu p token =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    exact mode_marker _ _
  | west g =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell]
    exact keyed_marker _ _
  | route mu p k port =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell]
    exact keyed_marker _ _
  | gate mu p =>
    right; left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.F0DelayTagged.gateBase]
    apply char_left
    apply char_left
    exact char_right _ (by decide : 'V' ∈ (":kTRV.H" : String).toList)

/-- Exact renderer; the gate frame is one plus r, not a second rendering of @F1. -/
theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (r : Fin 4)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r ≠
      Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)) := by
  rw [boundary_frame]
  intro equal
  have query := query_receives j p b en hen
  rcases source_marker g with tilde | marker | unused
  · have absent := frame_no '~' (by decide) _ (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
      query) f
    apply absent
    rw [← equal, Tile.Construction.Frames.Frozen.label, String.toList_append]
    exact List.mem_append_left _ tilde
  · have absent :=
      frame_no 'V' (by decide) _ (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids query).2
      f
    apply absent
    rw [← equal, Tile.Construction.Frames.Frozen.label, String.toList_append]
    exact List.mem_append_left _ marker
  · rw [unused] at equal
    have head := StationNamespace.query_head j p b en hen f
    rw [← equal] at head
    apply Tile.Construction.Family.OwnedCore.not_headIn_of_sep
      (by decide : Tile.Construction.Family.OwnedCore.Sep "UNUSED-EXCURSION-LABEL"
              StationNamespace.heads)
    exact head

theorem component_ne (r : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent r).stock)
        (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
        (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem r t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g r j p b en hen f hlabel

end DelayFields

theorem f_component (r : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Family.F0.family r).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, u =
        Tile.Construction.Frames.Frozen.tile r t := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at hu
  simp only [Finset.mem_union] at hu
  rcases hu with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart native member j p b en hen internal f r _ face).elim
  · exact (DelayFields.component_ne r u ht _ j p b en hen f face).elim
  · change u ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨native,member,rfl⟩

theorem u0_component (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock ∧ u =
        Tile.Construction.Frames.Frozen.tile r t := by
  obtain ⟨fam,owned⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := u)).mp hu
  rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨r,rfl⟩
  · exact (nonF_face_ne fam (by intro r equal; cases equal; exact nonF)
      u owned j p b en hen internal f _ face).elim
  · obtain ⟨t,ht,equal⟩ := f_component r u owned j p b en hen internal f face
    exact ⟨r,t,ht,equal⟩

theorem seam_station_ne (r : Fin 4) (q : Bool) (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork r q e ≠
        some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  by_cases output : e = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir r
  · subst e
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, Option.some.injEq] at face
    have separated := StationNamespace.Away.of_head StationNamespace.probe_sep
      (Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn (r+2) q)
    exact separated.outside (face.symm ▸ StationNamespace.query_head j p b en hen f)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output r q e output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork r q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family
            (Tile.Construction.Labels.Inventory.Fam.z10b r)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork r q ∈
          (Tile.Construction.Frames.Frozen.family r
          Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base r q
    exact StationNamespace.Z10B.installed r _ old e _ face
      (StationNamespace.query_head j p b en hen f)

theorem u5_component (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock ∧ u =
        Tile.Construction.Frames.Frozen.tile r t := by
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp hu with
    ⟨old,_⟩ | ⟨r,q,_,rfl⟩
  · exact u0_component u old j p b en hen internal f face
  · exact (seam_station_ne r q _ j p b en hen f face).elim

theorem station_owned (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    strTile j p b en ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  apply Tile.Construction.Family.InstalledTdn.tdn_srcStation_mem j p b
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,strTile j p b en)
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq]
  have entry : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,en.t) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f t ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f,?_⟩
  change Tile.Construction.Frames.Frozen.tile f t ∈ (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_right
  change Tile.Construction.Frames.Frozen.tile f t ∈
    (((Tile.Construction.Family.F0Tdn.componentFamily.lift
        (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) f).lift
          Tile.Construction.Family.F0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ ht

theorem new_port_ne (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (r : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
        (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a r i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a r i e _
      face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact DelayFields.boundary_ne _ r j p b en hen f reset.2.2.symm
  · exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) r
          (Tile.Construction.Frames.Frozen.tile f (strTile j p b en))
      (component_old _ (station_owned j p b en hen) f)
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) _ (station_input j p b en hen f)
          fresh.symm
  · exact DelayFields.boundary_ne l r j p b en hen f boundary.symm

/-- The same complete physical tile at an original internal TDN receiving face.
All original parameters and source membership remain the exact public telescope. -/
theorem star_station_internal_proof
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (internal : Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab en) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (inLab en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | new
  · obtain ⟨r,t,ht,rfl⟩ := u5_component u prior j p b en hen internal f face
    exact component_station_internal t ht j p b en hen internal f r face
  · obtain ⟨a,r,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp new
    exact (new_port_ne a r i _ j p b en hen f face).elim

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.StationRegistration in
open Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN) in
open Tile.Construction.Passes.Tdn.StationOrient (strTile) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN) in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL) in
theorem solution :
    ∀ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (internal : Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab en) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (inLab en)))),
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) :=
  @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal_proof
end
