-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.lft_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T07:50:42.014125+00:00
-- url     : https://prove2.me/submissions/158b6b38-5c67-45bf-bc4f-42a00f964be2

import Theorems.hex_56.hex_31.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_lift_route_mem
import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_76.hex_14.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_station_mem
import Theorems.hex_2f.hex_eb.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_copy_station
import Theorems.hex_d5.hex_92.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_reset_port_headIn
import Theorems.hex_9b.hex_3d.Thm_Tile_Construction_Orientation_Lft_Dead_nonF_ne
import Theorems.hex_14.hex_18.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_lift_station
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_29.hex_0f.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_safe
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_ee.hex_01.Thm_Tile_Construction_Family_OwnedPresent_oddPresents
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_92.hex_98.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copyLU_zm_lift3
import Theorems.hex_e3.hex_31.Thm_Tile_Construction_Family_FReceivingCompat_functional
import Theorems.hex_1e.hex_f2.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_trv_input_hasV
import Theorems.hex_54.hex_ff.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_functional
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_33.hex_62.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_copy_route
import Theorems.hex_5f.hex_f7.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeFamily_star_lift_route
import Theorems.hex_90.hex_ea.Thm_Tile_Construction_Travel_TrvStationRegistration_star_station
import Theorems.hex_64.hex_36.Thm_Tile_Construction_Travel_TrvStationRegistration_incoming_canonical
import Theorems.hex_da.hex_81.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_strTile_mem_station
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_bd.hex_da.Thm_Tile_Construction_Passes_Lift_PaintLiftPass_copyLU_zm
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_4f.hex_cf.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_lift_route_cases
import Theorems.hex_d0.hex_98.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_copy_cases
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_ca.hex_f0.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_stationTile_cases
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Lean
import Mathlib.Data.List.Infix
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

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

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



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

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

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

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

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

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ ents p b w, inOK p b en = true ∧ ∀ e, FaceF (ents p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ ents p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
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
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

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

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (p : Parity) (k : RouteKey) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR p k (inLabR en)) = some (relabel (tagR p k) en.t) ∧
      dirR (tagR p k (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.SealLN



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

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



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

open Tile.Construction.Prefix.PrefixeTypedOff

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

/-- **Every face label of the repaired PROBE station family is in the class.** -/
theorem station_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_headIn l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_headIn l).append _

/-- **Every face label of the retained PROBE reset family is in the class.** -/
theorem reset_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_headIn p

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

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The final exit is the keyed route's reset input**: at a productive final
state, the label the last fork produces on `yp` is the source reset-start
label `Tile.Construction.Passes.Lift.Lft1Route.resetStart p k` received by the route's first
tile. -/
theorem final_reset_spell (p : Parity) (q : State)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (hk : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = some k) :
    spellG (.rdr p q .reset) = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey at hk
  cases hf : finalKey q with
  | none => rw [hf] at hk; cases hk
  | some f =>
    rw [hf] at hk
    cases f <;> cases hk <;>
      (change resetStartSpell p q = _
       delta resetStartSpell Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
       rw [hf]
       rfl)

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

end LocalRoute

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

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 relabel_relabel)

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell allShapes GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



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

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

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

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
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
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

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

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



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

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step identity_written copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove relabel_relabel ents exitCell exitTile t0Tile routeG allShapes readerTileL liftDriver tx lastOf final_reset_spell)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU)

noncomputable section

/-- Copy passes are always productive: the identity state has key `D`. -/
theorem identity_key : finalRouteKey identityState = some .D := by decide

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass shearedStationPiece shearedRoutePiece shearedStationFamily shearedRouteFamily lift1Family)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode lftFamily copyFamily sourceBits)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabelMove tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR LR)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt copy_pass_eq)

noncomputable section

theorem sourceBits_one : sourceBits ⟨1, by decide⟩ false false = [true, false] := rfl

end

end Tile.Construction.Passes.Lift.PaintLiftStock



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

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

/-- The twelve heads are pairwise incomparable (66 literal prefix checks). -/
theorem tagsT_pairwise : tagsT.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeT_lt {l : LR} (hl : Shallow l) : codeT l < tagsT.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeT, tagsT]; decide)

/-- **Every shallow TDN spelling starts with the head of its constructor.** -/
theorem spellT_tag (j : Pass) (p : Bool) (l : LR) (hl : Shallow l) :
    ∃ r, (spellT j p l).toList = tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellT, tagsT, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
        Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
        Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
        Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
        Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
        Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
        Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
        Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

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

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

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

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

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

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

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

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in dirG_tag_nonpriv allShapesT spellG_comp_tag)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesT p b (written s b)).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in p s b (allShapesT p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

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

theorem rot_symm_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e.opposite =
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e).opposite := by
  change QuarterTurn.rotateDirection _ e.opposite = (QuarterTurn.rotateDirection _ e).opposite
  exact QuarterTurn.rotateDirection_opposite _ e

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG recv_in allShapes inFace_some spellG_comp_tag Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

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

theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedStationFamily.stock) :
    ∃ p s b en, en ∈ ents p b (written s b) ∧ t = strTile p s b en := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact stationTile_cases i

end Tile.Construction.Passes.Lift.Lft1StationOrient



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

-- source: Tile.Construction.Passes.Lift.Lft1RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR EntR allE eT eLo eW eH annotateR tagR dirR recvR faces_all recvR_in inFaceR inLabR spellR routeR txR TR LoR WR HR luE)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

theorem annotateR_mem : ∀ (pr : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (L : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR),
    ∀ en ∈ annotateR pr L, ∃ m ∈ L, en.t = m.2
  | _, [], en, hen => by simp [annotateR] at hen
  | pr, a :: rest, en, hen => by
    rcases List.mem_cons.mp hen with rfl | hen
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := annotateR_mem _ rest en hen
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

end Tile.Construction.Passes.Lift.Lft1RouteOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute recv_in allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_out EndsBr endsBr_append rot rot_symm_opposite)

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

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem rst_endsBr (p : Parity) (k : RouteKey) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.resetStart
  apply endsBr_append
  exact endsBr_br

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

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot rot_symm_opposite)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

theorem of_trv {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Tile.Construction.Travel.TrvLabelDir.RecvDir T i := h

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

/-- **A bond between two oriented tiles off the first input face is on the second input face.** -/
theorem pair {R : String → Direction 3 → Prop} (hR : Functional R) {T U : PhysicalTile 3 String}
    {i i' : Direction 3} (hT : OrientedBy R T i) (hU : OrientedBy R U i') (e : Direction 3)
    (L : String) (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' := by
  by_contra hne
  have r1 := hT.2 e L h1 he
  have r2 := hU.2 e.opposite L h2 hne
  rw [Direction.opposite_opposite] at r2
  exact Direction.opposite_ne_self e (hR _ _ _ r1 r2)

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

/-- **Every bond between two framed oriented tiles off the first input face is on the second
input face, and the frames agree.** -/
theorem framed {R : String → Direction 3 → Prop} (hR : Functional R) (hS : Safe R)
    {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy R T i) (hU : OrientedBy R U i') (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : Tile.Construction.Frames.Frozen.tile j T e = some L)
        (h2 : Tile.Construction.Frames.Frozen.tile j' U e.opposite = some L)
    (he : e ≠ rot j i) : j = j' ∧ e.opposite = rot j' i' := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h1 h2
  obtain ⟨a, ha, haL⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨c, hc, hcL⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl⟩ := frame_eq (oriented_fs hS hT _ a ha) (oriented_fs hS hU _ c hc)
    (haL.trans hcL.symm)
  refine ⟨rfl, ?_⟩
  rw [rot_symm_opposite] at hc
  have he' : (FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e ≠ i := by
    intro hx
    apply he
    rw [← hx]
    exact (Equiv.apply_symm_apply _ e).symm
  have hk := pair hR hT hU _ a ha hc he'
  rw [← rot_symm_opposite] at hk
  rw [← hk]
  exact (Equiv.apply_symm_apply _ e.opposite).symm

end Tile.Construction.Family.FOrientCore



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

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag recv_in allShapes inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR recvR_in inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  cases k <;> exact fs_append _ _ (by decide) (by decide)

theorem last_append (a c : String) (ch : Char) (hc : c.toList.getLast? = some ch) :
    (a ++ c).toList.getLast? = some ch := by
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

/-- A string ending in a one-character string after a non-`F` character is frame-safe. -/
theorem fs_snoc (x y : String) (c d : Char) (hy : y.toList = [d])
    (hx : x.toList.getLast? = some c) (hc : c ≠ 'F') : FrameSafe (x ++ y) := by
  right
  rw [String.toList_append, hy, List.reverse_append]
  show (d :: x.toList.reverse)[1]? ≠ some 'F'
  have h0 : x.toList.reverse[0]? = some c := by
    rw [← hx, ← List.head?_reverse]
    generalize x.toList.reverse = r
    cases r <;> rfl
  rw [List.getElem?_cons_succ, h0]
  intro h
  exact hc (Option.some.inj h)

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile recv_in allShapesT ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq roleTile tail0Tile inR inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe oriented_fs of_trv trv_safe)

/-- An oriented candidate that carries the label `label` on the query face `rot f d`
has `label` on its own input face `i`, in the query frame. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : Functional R) (safe : Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f d) =
        some (Tile.Construction.Frames.Frozen.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  -- keep the two components named: a `rfl` pattern would eliminate `label`
  obtain ⟨hframe, hlabel⟩ := frame_eq
    (oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  rw [hframe, hlabel] at ha
  have actual : t d = some label := by
    simpa only [rot, Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨hframe, same, same ▸ actual⟩
  · have output := oriented.2 d label actual same
    have impossible := functional label d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

end Tile.Construction.Travel.TrvStationInverse



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG allShapes inFace_some inLab recv_in spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem copy_mem_lft (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock) :
    t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ ht

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

end Tile.Construction.Passes.Lift.LftCopyGrammar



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

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL codeG_lt spellG_head tagsN_pairwise shp_of_code Shp shearN_form CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT sep_of_pairwise)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem code_of_head {γ : GLab} {k : ℕ} (hk : k < tagsN.length) {r : List Char}
    (h : (spellG γ).toList = tagsN[k]'hk ++ r) : codeG γ = k := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact sep_of_pairwise tagsN_pairwise (codeG_lt γ) hk (hr0.symm.trans h)

theorem nsn_of_code {γ : GLab} (hγ : CanonN γ = true) (hc : codeG γ ≠ 19) : NSN γ = true := by
  cases hs : NSN γ
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact absurd rfl hc
  · rfl

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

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

open Tile.Construction.Travel.TrvLabelDir (Char7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

theorem safe : Safe Recv := by
  rintro L d (ht | hl | hn)
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe L d hl
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe L d hn

theorem trv_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
    (Tile.Construction.Family.FOrientCore.of_trv h)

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

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT codeT_lt)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp shp_of_code shearN_form spellG_head codeG_lt)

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

-- source: Tile.Construction.Family.FirstLNReceiver
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Family.FirstLnFOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvLabelDir (NotBr Char7 notBr_append)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq fs_append)

open Tile.Construction.Family.FOrientCore (OrientedBy Safe)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

theorem delay_suffix (mu : Tile.Construction.Passes.Delay.Control.Mode) (s : String) :
    FrameSafe (s ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) ∧
      NotBr (s ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  rw [String.append_assoc]
  constructor
  · apply fs_append
    · cases mu <;> decide
    · cases mu <;> decide
  · apply notBr_append
    · cases mu <;> unfold NotBr <;> decide
    · cases mu <;> decide

theorem delay_close_suffix (mu : Tile.Construction.Passes.Delay.Control.Mode) (s : String) :
    FrameSafe (s ++ "]~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) ∧
      NotBr (s ++ "]~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) := by
  have h := delay_suffix mu (s ++ "]")
  cases mu <;>
    simpa [Tile.Construction.Passes.Delay.WestSpelling.modeSpell, String.append_assoc] using h

theorem delay_base_class (a : Tile.Construction.Passes.Delay.Core.Label) :
    (FrameSafe (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 ∧
      NotBr (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) ∨
    ∃ mu q, (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 =
      Tile.Construction.Family.F0DelayTagged.gateBase mu q := by
  cases a with
  | north mu port => exact Or.inl (delay_suffix mu _)
  | guide mu q s port =>
    cases port <;> exact Or.inl (delay_close_suffix mu _)
  | excursion mu q key port =>
    left
    change FrameSafe "UNUSED-EXCURSION-LABEL" ∧ NotBr "UNUSED-EXCURSION-LABEL"
    constructor
    · right; decide
    · unfold NotBr; decide
  | resetStart mu q key => exact Or.inl (delay_close_suffix mu _)
  | west w => exact Or.inl (delay_suffix w.mode _)
  | route mu q key port => exact Or.inl (delay_suffix mu _)
  | gate mu q => exact Or.inr ⟨mu, q, rfl⟩

theorem delay_gate_fs (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    FrameSafe (Tile.Construction.Family.F0DelayTagged.gateBase mu q) := by
  left
  cases mu <;> cases q <;> rfl

theorem delay_base_fs (a : Tile.Construction.Passes.Delay.Core.Label) :
    FrameSafe (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  rcases delay_base_class a with ⟨h, _⟩ | ⟨mu, q, he⟩
  · exact h
  · rw [he]
    exact delay_gate_fs mu q

theorem render_label (g : FGlue) :
    render g = Tile.Construction.Frames.Frozen.label g.2 g.1 := by
  rcases g with ⟨s, j⟩
  fin_cases j <;> simp [render, Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix, String.append_assoc]

end Tile.Construction.Family.FirstLnFOwner

namespace Tile.Construction.Family.InitialLnZ10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

namespace Z10B

end Z10B

end Tile.Construction.Family.InitialLnZ10B

namespace Tile.Construction.Family.FirstLNOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Family.FirstLNOwner

namespace Tile.Construction.Family.FirstLNContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL allShapes)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace)

end Tile.Construction.Family.FirstLNContact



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

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Family.FSideLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSideLft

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

/-- The source-name root is structural; this is not an enumeration of the 161 states. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c =>
      exact ⟨"q" ++ toString c, by
        rw [← String.append_assoc]
        exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k =>
      exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
        rw [← String.append_assoc]
        exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
            (by decide)⟩

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end Tile.Construction.Family.FSideLft



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) :
    (∃ m, l = Tile.Construction.Prefix.WorkingReset.namespaceReset m) ∨
      l = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ l =
          Tile.Construction.Prefix.WorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases Tile.Construction.Prefix.WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases Tile.Construction.Prefix.WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Prefix.EvenStationForeign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SDe (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn SDe Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SDe l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn SDe (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn SDe (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn SDe (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn SDe Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn SDe ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact Tile.Construction.Family.OwnedBaseAtWalk.stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SDe l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

end Tile.Construction.Prefix.EvenStationForeign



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

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN shearN_form)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG codeG_lt spellG_head Shp shp_of_code)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Passes.Tdn.ComponentOrient (code_of_head nsn_of_code)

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

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

-- source: Tile.Construction.Travel.CopyTravelSeam
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Travel.CopyTravelSeam

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zp zm)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Lift.PaintChain (Bonds BondChain)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

/-- The second copy pass already spells the real TRAVEL initial LO3. -/
theorem copy1_launch (p : Parity) (mode b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p.flip
      (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) b .lu zm =
      some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p (1 : Fin 2) mode) := by
  rfl

end Tile.Construction.Travel.CopyTravelSeam



end

end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Actual source membership determines the full incoming spelling. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
  rw [strTile_eq]
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

theorem framed_incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot, Equiv.symm_apply_apply, incoming_face p s b en hen, Option.map_some]

namespace SourceGrammar

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

/-- The original independent-frame statement is recovered using the
actual suffix and source closing bracket. Rendering is never treated as
a group action on previously rendered strings. -/
theorem star_station_framed (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g u (rot f en.ind) =
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)) :
    Tile.Construction.Frames.Frozen.tile g u = Tile.Construction.Frames.Frozen.tile f
        (strTile p s b en) := by
  by_cases zero : g.val = 0
  · have gz : g = 0 := Fin.ext zero
    subst g
    simpa only [Tile.Construction.Frames.Frozen.tile_zero] using
      star_station p s b en hen u hu f (by simpa only [Tile.Construction.Frames.Frozen.tile_zero]
                                              using face)
  have labelled := face
  rw [framed_incoming_face p s b en hen f, Tile.Construction.Frames.Frozen.tile_apply] at labelled
  obtain ⟨a, native, labels⟩ := Option.map_eq_some_iff.mp labelled
  have nonzero : f.val ≠ 0 := by
    intro fz
    rw [Tile.Construction.Travel.TrvComponentOrient.label_zero_eq f fz] at labels
    have closed := station_endsBr _ (incoming_canonical p s b en hen)
    change (spellG (tag p s b (inLab en))).toList.getLast? = some ']' at closed
    rw [← labels, Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 g zero a] at closed
    exact Tile.Construction.Travel.TrvComponentOrient.lastChar_ne g zero (Option.some.inj closed)
  have frames : g = f := by
    have chars := Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 g zero a
    rw [labels, Tile.Construction.Travel.TrvComponentOrient.label_last_ne0 f nonzero] at chars
    have same := Option.some.inj chars
    revert same zero nonzero
    fin_cases g <;> fin_cases f <;> decide
  subst f
  have base := Tile.Construction.Frames.Frozen.label_injective g labels
  rw [base] at native
  have input : u en.ind = some (spellG (tag p s b (inLab en))) := by
    simpa only [rot, Equiv.symm_apply_apply] using native
  have atZero : u (rot (0 : Fin 4) en.ind) =
      Tile.Construction.Frames.Frozen.tile 0 (strTile p s b en) (rot 0 en.ind) := by
    rw [Tile.Construction.Frames.Frozen.tile_zero]
    have zero_dir : rot (0 : Fin 4) en.ind = en.ind := by
      rcases en.ind with ⟨axis, sign⟩
      fin_cases axis <;> cases sign <;> rfl
    rw [zero_dir]
    exact input.trans (incoming_face p s b en hen).symm
  have original : u = strTile p s b en := by
    simpa only [Tile.Construction.Frames.Frozen.tile_zero] using star_station p s b en hen u hu 0
        atZero
  exact congrArg (Tile.Construction.Frames.Frozen.tile g) original

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

-- source: Tile.Construction.Passes.Lift.LftCopyReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef)

/-- Membership uses the original two-station WordIndex, not the auxiliary
standalone stationFamily or routeFamily. -/
theorem reference_mem (p : Parity) (j : Pass) (mu : Mode)
    (m : Tile.Construction.Passes.Lift.Lift1J.SMove) (hm : m ∈ copyRef p j mu) :
    m.2 ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p, j, mu, ⟨1, by decide⟩, false, false), ⟨i, hi⟩⟩, ?_⟩
  change ((copyRef p j mu).getD i (pos 0 0 0, fun _ => none)).2 = _
  rw [List.getD_eq_getElem _ _ hi]

theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

/-- Each actual coloured route entry is an original WordIndex generator.
The source head's launch output is retained; the prospective LU is absent. -/
theorem route_mem (p : Parity) (j : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    copyRouteTile p j mu en ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock := by
  obtain ⟨m, hm, same⟩ := route_witness en hen
  let m' := Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) m
  have member : m' ∈ copyRef p j mu := by
    rw [Tile.Construction.Passes.Lift.PaintLiftStock.copyRef,
        Tile.Construction.Passes.Lift.PaintLiftStock.sourceBits_one,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p j mu [true, false] (by simp)]
    exact List.mem_append_right _ (List.mem_map_of_mem hm)
  have result := reference_mem p j mu m' member
  simpa only [m', Tile.Construction.Passes.Lift.Lift1J.relabelMove, copyRouteTile, same] using
      result

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.FOrientCore (OrientedBy mono)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Passes.Lift.LftCopyGrammar

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute mem_dirs)

open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry

namespace Tile.Construction.Passes.Lift.LftCopyReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver

namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)

open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile)

open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving (elab-tactic dependency)
section

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.Construction.Family.OwnedCore

theorem sep_chars_sound {P H : List String} {PC HC : List (List Char)}
    (hp : P.map String.toList = PC) (hh : H.map String.toList = HC)
    (sep : SepChars PC HC) : ∀ p ∈ P, Sep p H := by
  intro p hpm h hhm
  apply sep p.toList _ h.toList _
  · rw [← hp]; exact List.mem_map_of_mem hpm
  · rw [← hh]; exact List.mem_map_of_mem hhm

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

end

-- source: Tile.Construction.Orientation.Lft
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Lft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem input_spec (s : Src) :
    OrientedBy RecvLft s.2.val (input0 s) ∧ (s.2.val (input0 s)).isSome = true :=
  Classical.choose_spec (Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented s.2.val
      s.2.property)

theorem input0_eq_of_oriented (s : Src) (i : Direction 3)
    (h : OrientedBy RecvLft s.2.val i) : input0 s = i := by
  classical
  by_contra different
  obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp (input_spec s).2
  have h1 := (input_spec s).1.1 L hL
  have h2 := h.2 (input0 s) L hL different
  have impossible := Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional _ _ _ h1 h2
  exact Direction.opposite_ne_self (input0 s) impossible.symm

theorem input_eq_of_oriented (s : Src) (i : Direction 3)
    (h : OrientedBy RecvLft s.2.val i) : input s = rot s.1 i := by
  unfold input
  rw [input0_eq_of_oriented s i h]

theorem sameBlock_neighbour (s : Src) (u : PhysicalTile 3 String) (e : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw s) u e)
    (he : e ≠ input s) (hu : SameBlock u) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  obtain ⟨f,t,ht,htile⟩ := hu
  let child : Src := ⟨f,⟨t,ht⟩⟩
  obtain ⟨L,h1,h2⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have h2' : Tile.Construction.Frames.Frozen.tile f t e.opposite = some L := by
    rw [htile]
    exact h2
  have direction : e.opposite = input child :=
    (Tile.Construction.Family.FOrientCore.framed
        Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe (input_spec s).1
          (input_spec child).1
      s.1 f e L h1 h2' he).2
  exact ⟨child,htile,direction⟩

theorem case_of_outputs (s : Src)
    (outputs : ∀ (u : PhysicalTile 3 String) (e : Direction 3),
      u ∈ starInventory.stock →
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u
          e →
      e ≠ input s → SameBlock u ∨ TRVChild u e) : Case s := by
  intro u e hu hpos
  by_cases he : e = input s
  · exact Or.inl he
  · rcases outputs u e hu hpos he with hs | hx
    · exact Or.inr (Or.inl (sameBlock_neighbour s u e hpos he hs))
    · exact Or.inr (Or.inr hx)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag spellG spellG2)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Lift.LftCopyGrammar (copyStationTile copyRouteTile recvLft_functional)

theorem allE_eq_actual :
    Tile.Construction.Passes.Lift.Lift1RouteJ.allE =
      Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE ++
          [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE,
    Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,List.append_assoc]

theorem actual_sub_all (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE := by
  rw [allE_eq_actual]
  exact List.mem_append_left _ hen

theorem copy_station_input (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : en.t en.ind = some (inLab en) :=
  Tile.Construction.Passes.Lift.Lift1J.inFace_some ((Tile.Construction.Passes.Lift.Lift1J.allShapes
      p b b).ent en hen).1

theorem copy_station_input_face (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.StationFace p b
        (tag p identityState b (inLab en)) :=
  ⟨en,hen,en.ind,by simp only [relabel,copy_station_input p b en hen,Option.map_some]⟩

theorem copy_station_input_recv (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.Lift1J.recvTile (tag p identityState b (inLab en)) =
      some (relabel (tag p identityState b) en.t) ∧
      Tile.Construction.Passes.Lift.Lift1J.dirG (tag p identityState b (inLab en)) = en.ind := by
  apply Tile.Construction.Passes.Lift.Lift1J.recv_in p identityState b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

theorem route_input_face (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  ⟨en,hen,en.ind,Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1⟩

theorem Native.input (a : Native) : a.tile a.dir = some a.label := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp only
        [Native.tile,Native.dir,Native.label,
        Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,relabel,hin,
      Option.map_some]
  | liftRoute p k en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).1
    simp only
        [Native.tile,Native.dir,Native.label,Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,
        relabel,hin,
      Option.map_some]
  | copyStation p j mu b en hen =>
    simp only [Native.tile,Native.dir,Native.label,copyStationTile,relabel,
      copy_station_input p b en hen,Option.map_some]
  | copyRoute p j mu en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).1
    simp only [Native.tile,Native.dir,Native.label,copyRouteTile,relabel,hin,Option.map_some]

theorem Native.receiving (a : Native) : RecvLft a.label a.dir := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    refine Or.inl (Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,?_⟩,rfl,?_⟩)
    · simp only [relabel,hin,Option.map_some]
    · exact (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
        (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen).2
  | liftRoute p k en hen =>
    have all := actual_sub_all en hen
    exact Or.inl (Or.inr ⟨p,k,_,route_input_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en all).2⟩)
  | copyStation p j mu b en hen =>
    exact Or.inr (Or.inl ⟨p,j,mu,b,_,copy_station_input_face p b en hen,rfl,
      (copy_station_input_recv p b en hen).2⟩)
  | copyRoute p j mu en hen =>
    have all := actual_sub_all en hen
    exact Or.inr (Or.inr ⟨p,j,mu,_,route_input_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en all).2⟩)

theorem Native.member (a : Native) :
    a.tile ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  cases a with
  | liftStation p s b en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_left _
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p s b en hen)
  | liftRoute p k en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_right _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)
  | copyStation p j mu b en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu b en hen)
  | copyRoute p j mu en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
      (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu en hen)

theorem Native.of_member (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ∃ a : Native, t =
        a.tile := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hl | hc
  · rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at hl
    rcases hl with hs | hr
    · obtain ⟨p,s,b,en,hen,he⟩ := Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases
        t hs
      exact ⟨.liftStation p s b en hen,he⟩
    · obtain ⟨p,k,en,hen,he⟩ :=
        Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_cases t hr
      exact ⟨.liftRoute p k en hen,he⟩
  · rcases Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.copy_cases t hc with
      ⟨p,j,mu,b,en,hen,he⟩ | ⟨p,j,mu,en,hen,he⟩
    · exact ⟨.copyStation p j mu b en hen,he⟩
    · exact ⟨.copyRoute p j mu en hen,he⟩

theorem Native.oriented (a : Native) :
    OrientedBy RecvLft a.tile a.dir := by
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented a.tile
      a.member
  by_cases same : a.dir = i
  · simpa only [same] using oriented
  · have outgoing := oriented.2 a.dir a.label a.input same
    have absurd := recvLft_functional a.label a.dir a.dir.opposite a.receiving outgoing
    exact (Direction.opposite_ne_self a.dir absurd.symm).elim

namespace Boundary

theorem trv_lu_receiver_framed
    (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock) (f g : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile g u zm =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p s
          false .lu) zm) :
    Tile.Construction.Frames.Frozen.tile g u =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvReader.readerTile p s
          false .lu) := by
  obtain ⟨en,hhead,_,htile⟩ :=
    (Tile.Construction.Travel.J.allShapesT p false (Tile.Construction.Travel.TrvControl.written s
        false)).head
  have hen : en ∈ Tile.Construction.Travel.J.entsT p false
      (Tile.Construction.Travel.TrvControl.written s false) :=
    List.mem_of_mem_head? hhead
  have hind : en.ind = zm := by
    by_contra hne
    have hface : Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Travel.J.tag p s false) en.t zm =
        some (Tile.Construction.Travel.J.GLab.rdr p s (.lo false 3)) := by
      rw [htile]
      rfl
    have hout := Tile.Construction.Travel.TrvStationOrient.face_out p s false en hen zm
      (Tile.Construction.Travel.J.GLab.rdr p s (.lo false 3)) hface (Ne.symm hne)
    have impossible : zm = zp := hout
    exact (by decide : zm ≠ zp) impossible
  have hsame : Tile.Construction.Travel.TrvStationOrient.strTile p s false en =
      Tile.Construction.Travel.TrvReader.readerTile p s false .lu := by
    simpa only [Tile.Construction.Travel.TrvStationOrient.strTile,htile,
        Tile.Construction.Travel.J.roleL] using
      (Tile.Construction.Travel.J.readerTile_eqT p s false .lu).symm
  have hrot : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [hind]
    fin_cases f <;> rfl
  have h := Tile.Construction.Travel.TrvStationRegistration.star_station_framed
    p s false en hen u hu f g (by simpa only [hrot,hsame] using face)
  simpa only [hsame] using h

theorem copy1_trv_receiver (p : Parity) (mu : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) :
    u = Tile.Construction.Frames.Frozen.tile f (travelFirst p mu) := by
  have hbase : travelFirst p mu zm = some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1
      mu) :=
    Tile.Construction.Travel.CopyTravelSeam.copy1_launch p mu false
  have hrot : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val)).symm zm = zm := by
    fin_cases f <;> rfl
  have htarget : Tile.Construction.Frames.Frozen.tile f (travelFirst p mu) zm =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu)) := by
    rw [Tile.Construction.Frames.Frozen.tile_apply,hrot,hbase]
    rfl
  have h := trv_lu_receiver_framed p.flip
    (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) u hu f 0
    (by simpa only [Tile.Construction.Frames.Frozen.tile_zero,travelFirst] using face.trans
            htarget.symm)
  simpa only [Tile.Construction.Frames.Frozen.tile_zero,travelFirst] using h

end Boundary

theorem rot_opp (f : Fin 4) (d : Direction 3) :
    rot f d.opposite = (rot f d).opposite :=
  Tile.Construction.Family.OwnedFrame.turnJ_opp f d

theorem rot_zm (f : Fin 4) : rot f zm = zm := by
  fin_cases f <;> rfl

theorem rot_zp (f : Fin 4) : rot f zp = zp := by
  fin_cases f <;> rfl

theorem lift_route_mem (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)

theorem copy_route_mem (p : Parity) (j : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    copyRouteTile p j mu en ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock :=
  Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu en hen)

theorem fibre_block (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (d : Direction 3) (L : String) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (hf : starInventory.fibre (rot f d) (some (Tile.Construction.Frames.Frozen.label f L)) =
      {Tile.Construction.Frames.Frozen.tile f t})
    (hface : u (rot f d) = some (Tile.Construction.Frames.Frozen.label f L)) : SameBlock u := by
  have member : u ∈ starInventory.fibre (rot f d)
      (some (Tile.Construction.Frames.Frozen.label f L)) := by
    rw [Tile.Construction.Family.Inventory.mem_fibre]
    exact ⟨hu,hface⟩
  rw [hf,Finset.mem_singleton] at member
  exact ⟨f,t,ht,member.symm⟩

theorem annotated_head (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (moves : List Tile.Construction.Passes.Lift.Lift1J.MoveL) (en : Ent)
    (head : (Tile.Construction.Passes.Lift.Lift1J.annotate pred moves).head? = some en) :
    en.ind = Tile.Construction.Passes.Lift.Lift1J.dirTo en.c pred := by
  cases moves with
  | nil => cases head
  | cons m rest =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,Option.some.injEq]
        at head
    subst en
    rfl

theorem station_head_input (p : Parity) (b w : Bool) (en : Ent)
    (head : (ents p b w).head? = some en) (cell : en.c = (-1, 1, 1)) :
    en.ind = zm := by
  have h := annotated_head Tile.Construction.Passes.Lift.Lift1J.parentC
      (Tile.Construction.Passes.Lift.Lift1J.stationL p b w) en head
  rw [cell] at h
  exact h.trans (by decide)

theorem copy_lu_mem (p : Parity) (pass : Pass) (mu : Mode) :
    Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  obtain ⟨en,head,_,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have full : copyStationTile p pass mu false en =
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu := by
    rw [copyStationTile,tile]
    rfl
  rw [← full]
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p pass mu false en
      (List.mem_of_mem_head? head))

theorem copy_lu_fibre (f : Fin 4) (p : Parity) (pass : Pass) (mu : Mode) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p identityState 3))))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p
          pass mu)} := by
  obtain ⟨en,head,cell,tile⟩ := (Tile.Construction.Passes.Lift.Lift1J.allShapes p false false).head
  have direction := station_head_input p false false en head cell
  have label : spellG2 pass mu (tag p identityState false (inLab en)) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell pass mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p identityState 3)) := by
    rw [inLab,tile,direction]
    rfl
  have full : copyStationTile p pass mu false en =
      Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p pass mu := by
    rw [copyStationTile,tile]
    rfl
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p pass mu
      false en
    (List.mem_of_mem_head? head) f
  rw [direction,label,full] at h
  exact h

theorem lift_launch_fibre (f : Fin 4) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU
          p.flip 0 (decide (key = .T)))} := by
  have same := Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU_zm p key)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 _
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p.flip identityState 3)) =
      Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key at same
  rw [← same]
  exact copy_lu_fibre f p.flip 0 _

theorem copy0_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU
          p.flip 1 mu)} := by
  have same := Option.some.inj (Tile.Construction.Passes.Lift.PaintLiftCopy.copyLU_zm_lift3 p mu)
  change Tile.Construction.Passes.Lift.CopyFamily.copySpell 1 mu
    (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p.flip identityState 3)) =
      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu at same
  have h := copy_lu_fibre f p.flip 1 mu
  rw [same] at h
  exact h

theorem route_output (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind) :
    (∃ n ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,
      d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR n) ∨
      (d = zp ∧ l = .launch) := by
  rcases (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en (actual_sub_all en hen)).2 d with
    hb | hi | ⟨n,hn,hd,hface⟩
  · rw [hl] at hb
    cases hb
  · exact (he hi).elim
  · have hs : l = Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR n :=
      Option.some.inj (hl.symm.trans hface)
    rw [allE_eq_actual] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact Or.inl ⟨n,hn,hd,hs⟩
    · have hn : n = Tile.Construction.Passes.Lift.Lift1RouteJ.luE := List.mem_singleton.mp hn
      subst n
      exact Or.inr ⟨hd,hs⟩

theorem lift_route_output (p : Parity) (key :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p key l))) :
    SameBlock u ∨ TRVChild u (rot f d) := by
  rcases route_output en hen d l hl he with ⟨n,hn,hd,hlabel⟩ | ⟨rfl,rfl⟩
  · left
    have direction : (rot f d).opposite = rot f n.ind := by
      rw [hd,rot_opp,Direction.opposite_opposite]
    exact fibre_block f _ (lift_route_mem p key n hn) _ _ u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p key n hn f)
      (by simpa only [direction,hlabel] using face)
  · left
    have hface : u (rot f zm) =
        some
            (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key)) := by
      have hdir : (rot f zp).opposite = rot f zm := by rw [rot_zp, rot_zm]; rfl
      have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
          Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key := rfl
      rw [← hdir, ← hlab]
      exact face
    exact fibre_block f _ (copy_lu_mem p.flip 0 (decide (key = .T))) zm
      (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p key) u hu (lift_launch_fibre f p key)
          hface

theorem copy_route_output (p : Parity) (pass : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu) l))) :
    SameBlock u ∨ TRVChild u (rot f d) := by
  rcases route_output en hen d l hl he with ⟨n,hn,hd,hlabel⟩ | ⟨rfl,rfl⟩
  · left
    have direction : (rot f d).opposite = rot f n.ind := by
      rw [hd,rot_opp,Direction.opposite_opposite]
    exact fibre_block f _ (copy_route_mem p pass mu n hn) _ _ u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p pass mu n hn f)
      (by simpa only [direction,hlabel] using face)
  · by_cases zero : pass.val = 0
    · have hpass : pass = 0 := Fin.ext zero
      subst pass
      left
      have hface : u (rot f zm) =
          some
              (Tile.Construction.Frames.Frozen.label f
              (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu)) := by
        have hdir : (rot f zp).opposite = rot f zm := by rw [rot_zp, rot_zm]; rfl
        have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 0 mu)
            Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
                Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu := rfl
        rw [← hdir, ← hlab]
        exact face
      exact fibre_block f _ (copy_lu_mem p.flip 1 mu) zm
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 0 mu) u hu
            (copy0_launch_fibre f p mu) hface
    · have hpass : pass = 1 := Fin.ext (by omega)
      subst pass
      right
      refine ⟨f,p.flip,mu,?_,?_⟩
      · exact (Boundary.copy1_trv_receiver p mu f u hu
          (by have hdir : (rot f zp).opposite = zm := by rw [rot_zp]; rfl
              have hlab : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mu)
                  Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch =
                      Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu := rfl
              rw [← hdir, ← hlab]
              exact face)).symm
      · rw [rot_zp]
        rfl

/-- The literal pieces of the LIFT reset spellings carry neither `V` nor `~`, and neither
character is a digit. -/
theorem reset_literals (c : Char) (hc : c = 'V' ∨ c = '~') :
    c ∉ ("LFT1D" : String).toList ∧ c ∉ ("LFT1T" : String).toList ∧
      c ∉ ("dormant-bad" : String).toList ∧ c ∉ ("LFT1.q" : String).toList ∧
      c ∉ ("LFT1.H" : String).toList ∧ c ∉ ("LFT1.END." : String).toList ∧
      c ∉ ("dormant-" : String).toList ∧ c ∉ ("c43-r1-reset-start[" : String).toList ∧
      c ∉ ("e" : String).toList ∧ c ∉ ("o" : String).toList ∧ c ∉ ("," : String).toList ∧
      c ∉ ("]" : String).toList ∧ c.isDigit = false := by
  rcases hc with rfl | rfl <;> decide

theorem reset_avoids (c : Char) (hc : c = 'V' ∨ c = '~')
    (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s).toList := by
  obtain ⟨lD, lT, lBad, lq, lH, lEnd, lDormant, lStart, lE, lO, lComma, lClose, lDigit⟩ :=
    reset_literals c hc
  have app {a b : String} (ha : c ∉ a.toList) (hb : c ∉ b.toList) :
      c ∉ (a ++ b).toList := by
    simpa only [String.toList_append,List.mem_append,not_or] using And.intro ha hb
  have key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
      c ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k).toList := by
    cases k
    · exact lD
    · exact lT
    · exact lBad
  have name : c ∉ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
    change c ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s)).toList
    generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = n
    cases n with
    | q n =>
      apply app lq
      intro member
      have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c
          (by simpa using member)
      rw [lDigit] at digit
      exact Bool.false_ne_true digit
    | header => exact lH
    | final k => exact app lEnd (key k)
  have token : c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s).toList := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    split
    · exact lD
    · exact lT
    · exact lBad
    · exact app lDormant name
  have parity : c ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList := by
    cases p <;> first | exact lE | exact lO
  change c ∉ ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p ++
      "," ++
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]").toList
  exact app (app (app (app lStart parity) lComma) token) lClose

theorem reset_recv (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) ym :=
  Or.inl ⟨Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p q .reset,rfl,rfl,rfl⟩

theorem reset_safe (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) :=
  Or.inl (Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p q)

theorem trv_reset_ne (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,oriented,marker⟩ := Tile.Construction.Passes.Tdn.RouteReceiving.trv_input_hasV t ht
  obtain ⟨_,_,actual⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.trv_mono oriented)
    _ ym (Or.inr (Or.inl (reset_recv p q))) f j face
  exact reset_avoids 'V' (Or.inl rfl) p q (marker _ actual)

theorem tdm_reset_ne (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨_,same⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs
        Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      oriented _ a ha) (reset_safe p q) labels
  rw [same] at ha
  set e : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (rot f ym) with he
  rcases Classical.em (e = i) with hi | hi
  · subst hi
    exact reset_avoids '~' (Or.inr rfl) p q
      (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (oriented.1 _ ha))
  · exact reset_avoids '~' (Or.inr rfl) p q
      (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (oriented.2 _ _ ha hi))

/-- The literal pieces of the LIFT reset tokens that carry `L`. -/
theorem reset_literals_L :
    'L' ∈ ("LFT1D" : String).toList ∧ 'L' ∈ ("LFT1T" : String).toList ∧
      'L' ∈ ("LFT1." : String).toList := by
  decide

/-- Every LIFT reset label except the `dormant-bad` token carries `L`. -/
theorem lft_reset_hasL (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (h : Tile.Construction.Passes.Lift.Lft1Control.finalKey q ≠ some .dormantBad) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList := by
  obtain ⟨hD, hT, hL⟩ := reset_literals_L
  have token : 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q).toList := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    split
    · exact hD
    · exact hT
    · rename_i hk
      exact (h hk).elim
    · obtain ⟨r, hr⟩ := Tile.Construction.Family.FSideLft.lft_stateName_head q
      rw [hr, String.toList_append, String.toList_append]
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl hL)))
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  simp only [String.toList_append, List.mem_append]
  tauto

/-- A TDN label with the reset head is a TDN reset spelling. -/
theorem tdn_reset_form {L : String} {d : Direction 3}
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn L d)
    (hhead : ∃ rest, L.toList = "c43-r1-reset-start[".toList ++ rest) :
    ∃ (a : Tile.Construction.Passes.Tdn.Core.Pass) (b : Tile.Construction.Passes.Tdn.Core.Parity),
      L = Tile.Construction.Passes.Tdn.Core.resetStart a b := by
  rcases h with ⟨g, hg, rfl, rfl⟩ | ⟨j, p, en, hen, rfl, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hc : Tile.Construction.Probe.SpellFaithful3.codeG g = 18 :=
      Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) hr
    have hs : Tile.Construction.Probe.SpellFaithful3.NSN g = true :=
      Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hg (by omega)
    have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 g := hc ▸
        Tile.Construction.Probe.SpellFaithful3.shp_of_code g hg hs
    obtain ⟨a, b, rfl⟩ := hsh
    exact ⟨a, b, rfl⟩
  · obtain ⟨rest, hr⟩ := hhead
    have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
    obtain ⟨r, hr0⟩ :=
      Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
    have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
      Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
          Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
        (hr0.symm.trans hr)
    have hl : Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
      cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
        simp only [hli,Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
        first | rfl | omega
    rw [hl]
    exact ⟨j, p, rfl⟩

/-- TDN reset spellings are never the even LIFT `dormant-bad` reset label. -/
theorem resetStart_ne_dormantE (a : Tile.Construction.Passes.Tdn.Core.Pass)
    (b : Tile.Construction.Passes.Tdn.Core.Parity) :
    Tile.Construction.Passes.Tdn.Core.resetStart a b ≠ "c43-r1-reset-start[e,dormant-bad]" := by
  cases b <;> fin_cases a <;> decide

/-- TDN reset spellings are never the odd LIFT `dormant-bad` reset label. -/
theorem resetStart_ne_dormantO (a : Tile.Construction.Passes.Tdn.Core.Pass)
    (b : Tile.Construction.Passes.Tdn.Core.Parity) :
    Tile.Construction.Passes.Tdn.Core.resetStart a b ≠ "c43-r1-reset-start[o,dormant-bad]" := by
  cases b <;> fin_cases a <;> decide

theorem no_tdn_lft_reset
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (d : Direction 3) :
    ¬ Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) d := by
  intro h
  have hhead : ∃ rest,
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList =
        "c43-r1-reset-start[".toList ++ rest := by
    refine ⟨(Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ ",".toList ++
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q).toList ++ "]".toList, ?_⟩
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
    simp only [String.toList_append, List.append_assoc]
  by_cases hbad : Tile.Construction.Passes.Lift.Lft1Control.finalKey q = some .dormantBad
  · obtain ⟨a, b, hL⟩ := tdn_reset_form h hhead
    have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-bad" := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hbad]
    cases p
    · have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
        rw [htok]
        decide
      exact resetStart_ne_dormantE a b (hL.symm.trans hlit)
    · have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
        rw [htok]
        decide
      exact resetStart_ne_dormantO a b (hL.symm.trans hlit)
  · exact (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids h).1 (lft_reset_hasL p q hbad)

theorem tdn_reset_ne
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨i,hor,_⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨L,hL,he⟩ := Option.map_eq_some_iff.mp face
  let d0 : Direction 3 :=
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (rot f ym)
  have hnat : t d0 = some L := hL
  have hs := Tile.Construction.Family.FOrientCore.oriented_fs
    Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe hor d0 L hnat
  have hq : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) :=
    Or.inl (Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p q)
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq hs hq he).2
  rw [same] at hnat
  rcases Classical.em (d0 = i) with hd | hd
  · subst hd
    exact no_tdn_lft_reset p q d0 (hor.1 _ hnat)
  · exact no_tdn_lft_reset p q d0.opposite (hor.2 d0 _ hnat hd)

namespace Dead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

theorem head (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none) (f : Fin 4) :
    HeadIn heads (query f p q) := by
  have hcases : Tile.Construction.Passes.Lift.Lft1Control.finalKey q = none ∨
      Tile.Construction.Passes.Lift.Lft1Control.finalKey q = some .dormantBad := by
    cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey q with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | D => simp [Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey, h] at hdead
      | T => simp [Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey, h] at hdead
      | dormantBad => exact Or.inr rfl
  rcases hcases with hk | hk
  · obtain ⟨r, hr⟩ := Tile.Construction.Family.FSideLft.lft_stateName_head q
    have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-" ++
        ("LFT1." ++ r) := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hk, hr]
    cases p
    · refine ⟨"c43-r1-reset-start[e,dormant-LFT1.", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-LFT1." ++ (r ++ "]") := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        rw [show ((("c43-r1-reset-start[" ++ "e") ++ ",") ++
              ("dormant-" ++ ("LFT1." ++ r))) =
            "c43-r1-reset-start[e,dormant-LFT1." ++ r from by
          rw [← String.append_assoc, ← String.append_assoc]
          rw [show ((("c43-r1-reset-start[" ++ "e") ++ ",") ++ "dormant-") ++ "LFT1." =
              "c43-r1-reset-start[e,dormant-LFT1." from by decide]]
        rw [String.append_assoc]
      have hq : (query f .even q).toList =
          "c43-r1-reset-start[e,dormant-LFT1.".toList ++
            (r.toList ++ ("]".toList ++ (Tile.Construction.Frames.Frozen.suffix f).toList)) := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append, String.toList_append, String.toList_append]
        simp only [List.append_assoc]
      rw [hq]
      exact List.prefix_append _ _
    · refine ⟨"c43-r1-reset-start[o,dormant-LFT1.", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-LFT1." ++ (r ++ "]") := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        rw [show ((("c43-r1-reset-start[" ++ "o") ++ ",") ++
              ("dormant-" ++ ("LFT1." ++ r))) =
            "c43-r1-reset-start[o,dormant-LFT1." ++ r from by
          rw [← String.append_assoc, ← String.append_assoc]
          rw [show ((("c43-r1-reset-start[" ++ "o") ++ ",") ++ "dormant-") ++ "LFT1." =
              "c43-r1-reset-start[o,dormant-LFT1." from by decide]]
        rw [String.append_assoc]
      have hq : (query f .odd q).toList =
          "c43-r1-reset-start[o,dormant-LFT1.".toList ++
            (r.toList ++ ("]".toList ++ (Tile.Construction.Frames.Frozen.suffix f).toList)) := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append, String.toList_append, String.toList_append]
        simp only [List.append_assoc]
      rw [hq]
      exact List.prefix_append _ _
  · have htok : Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell q = "dormant-bad" := by
      unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
      rw [hk]
    cases p
    · refine ⟨"c43-r1-reset-start[e,dormant-bad]", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .even q =
          "c43-r1-reset-start[e,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        decide
      have hq : (query f .even q).toList =
          "c43-r1-reset-start[e,dormant-bad]".toList ++
            (Tile.Construction.Frames.Frozen.suffix f).toList := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append]
      rw [hq]
      exact List.prefix_append _ _
    · refine ⟨"c43-r1-reset-start[o,dormant-bad]", by decide, ?_⟩
      have hlit : Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell .odd q =
          "c43-r1-reset-start[o,dormant-bad]" := by
        unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
            Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell
        rw [htok]
        decide
      have hq : (query f .odd q).toList =
          "c43-r1-reset-start[o,dormant-bad]".toList ++
            (Tile.Construction.Frames.Frozen.suffix f).toList := by
        unfold query Tile.Construction.Frames.Frozen.label
        rw [hlit, String.toList_append]
      rw [hq]
      exact List.prefix_append _ _

theorem Away.literal {a : String} (h : Sep a heads) : Away a :=
  ⟨a, "", h, (String.append_empty).symm⟩

theorem Away.append {a : String} (h : Away a) (x : String) :
    Away (a ++ x) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ x, hp, String.append_assoc⟩

theorem Away.outside {a : String} (h : Away a) :
    ¬ HeadIn heads a := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

theorem Away.of_head {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h heads) (source : HeadIn H a) : Away a := by
  obtain ⟨pre, hp, tail, htail⟩ := source
  exact ⟨pre, String.ofList tail, sep pre hp,
    by apply String.toList_injective; simpa using htail.symm⟩

theorem Away.of_stem {H : List String} {a : String}
    (sep : ∀ h ∈ H, Sep h heads) (source : StemIn H a) : Away a :=
  Away.of_head sep (HeadIn.of_stemIn source)

theorem z10_core_away (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (a : String) (face : t e = some a) : Away a := by
  rcases (Tile.Construction.FrameZero.Core.mem_core_stock t).mp ht with
    ht | ht | ht | ht | ht | ht
  · obtain ⟨s, b, q, source, hs, rfl⟩ :=
      (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp face
    exact Away.of_head
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
              exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                  (P := Tile.Construction.Family.OwnedFrameZero.oddHeads) (H := heads) rfl rfl (by decide +kernel))))
      (Tile.Construction.Family.OwnedPresent.oddPresents s b q source hs e g hg)
  · obtain ⟨r, rfl, _⟩ :=
      (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e a t).mp
        (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, face⟩)
    rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e a face with
      ⟨m, rfl⟩ | rfl | rfl
    · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; ((
                                                                             repeat (first
                                                                                 | (exact Away.literal (by decide))
                                                                                 | apply Away.append)))
    · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]; ((
                                                                         repeat (first
                                                                             | (exact Away.literal (by decide))
                                                                             | apply Away.append)))
    · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]; ((
                                                                          repeat (first
                                                                              | (exact Away.literal (by decide))
                                                                              | apply Away.append)))
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    cases port <;>
      dsimp only [Tile.Construction.Prefix.Return.spell, Tile.Construction.Prefix.Return.lab] <;>
      ((
          repeat (first
              | (exact Away.literal (by decide))
              | apply Away.append)))
  · obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some a at face
    obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
    cases port with
    | launch =>
      exact Away.of_head
        (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
                exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                    (P := Tile.Construction.FrameZero.ProbeTailOwnClass.HP5) (H := heads) rfl rfl (by decide +kernel))))
        (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn _)
    | _ =>
      dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
        Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit]
      ((
          repeat (first
              | (exact Away.literal (by decide))
              | apply Away.append)))
  · exact Away.of_head
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
              exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                  (P := Tile.Construction.FrameZero.ProbeTailOwnClass.HP5) (H := heads) rfl rfl (by decide +kernel))))
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn t ht e a face)
  · exact Away.of_head
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
              exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                  (P := Tile.Construction.FrameZero.ProbeTailOwnClass.HP5) (H := heads) rfl rfl (by decide +kernel))))
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn t ht e a face)

theorem z10_free (jf : Fin 4) :
    Free (HeadIn heads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b jf)) := by
  intro t ht e a face incoming
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨base, source, render⟩ :=
    Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound jf i e a face
  have away : Away base := by
    rcases source with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Away.of_stem
        (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
                exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                    (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (H := heads) rfl rfl (by decide +kernel))))
        (Tile.Construction.Prefix.EvenStationForeign.seed_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact Away.of_stem
        (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
                exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                    (P := Tile.Construction.Prefix.EvenStationForeign.SDe) (H := heads) rfl rfl (by decide +kernel))))
        (Tile.Construction.Prefix.EvenStationForeign.drop_stem _
          (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi)
    · exact z10_core_away _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ base hi
  have framed : HeadIn heads (Tile.Construction.Frames.Frozen.label jf base) := by
    rw [render]
    exact incoming
  exact (away.append (Tile.Construction.Frames.Frozen.suffix jf)).outside framed

theorem reset_br (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) := by
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  apply Tile.Construction.Travel.TrvStationOrient.endsBr_append
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_br

theorem delay_base_ne (g : Tile.Construction.Passes.Delay.Core.Label)
    (p : Parity) (q : State) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 ≠
      Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q := by
  intro eqLabel
  rcases Tile.Construction.Family.FirstLnFOwner.delay_base_class g with
    ⟨_, notBr⟩ | ⟨mu, r, gate⟩
  · exact notBr (eqLabel.symm ▸ reset_br p q)
  · rw [gate] at eqLabel
    have hc :
        (Tile.Construction.Family.F0DelayTagged.gateBase mu r).toList[7]? = some 'n' := by
      cases mu <;> cases r <;> rfl
    rw [eqLabel] at hc
    have hr :
        (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q).toList[7]? = some 'r' := by
      obtain ⟨rest, hrest⟩ := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p q
      rw [hrest]
      rfl
    exact (by decide : (some 'n' : Option Char) ≠ some 'r')
      (hc.symm.trans hr)

theorem boundary_ne_query
    (frame f : Fin 4) (g : Tile.Construction.Passes.Delay.Core.Label)
    (p : Parity) (q : State) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g frame ≠ query f p q := by
  intro equal
  change Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel frame
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g)) =
      Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) at equal
  rw [Tile.Construction.Family.FirstLnFOwner.render_label] at equal
  have base :
      (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q :=
    (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Family.FirstLnFOwner.delay_base_fs g) (Or.inl (reset_br p q))
      equal).2
  exact delay_base_ne g p q base

theorem query_first (f : Fin 4) (p : Parity) (q : State) :
    (query f p q).toList[0]? = some 'c' := by
  change ((Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q) ++
    Tile.Construction.Frames.Frozen.suffix f).toList[0]? = some 'c'
  apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell
  repeat (first
    | decide
    | apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append)

theorem newTile_ne
    (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (frame f : Fin 4)
    (p : Parity) (q : State)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
    (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a frame i e ≠ some (query f p q) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh
      a frame i e (query f p q) face with
    ⟨_, _, boundary⟩ | ⟨n, fresh⟩ | ⟨d, l, sourceFinal, _, boundary⟩
  · exact boundary_ne_query frame f _ p q boundary.symm
  · have hc := query_first f p q
    rw [fresh, Tile.Construction.Passes.Delay.DepositRepairInternal.freshRendered_first] at hc
    exact (by decide : (some '!' : Option Char) ≠ some 'c') hc
  · exact boundary_ne_query frame f l p q boundary.symm

theorem N_ne (f : Fin 4) (p : Parity) (q : State)
    (u : PhysicalTile 3 String) (member : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (e : Direction 3) :
    u e ≠ some (query f p q) := by
  obtain ⟨a, frame, i, rfl⟩ :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp member
  exact newTile_ne a frame f p q i e

theorem seam_ne (frame f : Fin 4) (b : Bool)
    (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork frame b e ≠ some (query f p q) := by
  intro face
  by_cases output : e = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir frame
  · subst e
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have eqLabel := Option.some.inj face
    have hs := seam_grammar (frame + 2) b
    rw [eqLabel] at hs
    exact (not_headIn_of_stemIn (H := heads) (P := seamStems)
      (by (open Tile.Construction.Passes Tile.Construction.Passes.Tdn Tile.Construction.Passes.Tdn.RouteReceiving Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ Tile.Construction.Passes.Tdn.Core Tile.Construction.Passes.Lift.SpellFaithful in (
              exact Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement.sep_chars_sound
                  (P := seamStems) (H := heads) rfl rfl (by decide +kernel)))) hs) (head p q hdead f)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output frame b e output] at face
    have member :
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork frame b ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b frame)).stock :=
      Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base frame b
    exact z10_free frame _ member e _ face (head p q hdead f)

theorem star_owner
    (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3) (face : u e = some (query f p q)) :
    ∃ j, u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).stock := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
    ⟨old, _⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, _⟩ | ⟨j, b, _, rfl⟩
    · obtain ⟨fam, member⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases sourceF : ∃ j, fam = .f j
      · obtain ⟨j, rfl⟩ := sourceF
        exact ⟨j, member⟩
      · exact (nonF_ne fam (fun j h => sourceF ⟨j, h⟩)
          u member e p q hdead f face).elim
    · exact (seam_ne j f b p q hdead e face).elim
  · exact (N_ne f p q u fresh e face).elim

end Dead

theorem dly_reset_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (f : Fin 4) :
    t (rot f ym) ≠
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q)) := by
  intro face
  obtain ⟨v,hv,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  obtain ⟨g,_,labels⟩ := Option.map_eq_some_iff.mp face
  exact Dead.boundary_ne_query j f g p q labels

theorem f_reset_block (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock)
    (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State) (f : Fin 4)
    (face : t (rot f ym) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q))) :
    SameBlock t := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_reset_ne p q v hv f j face).elim
  · exact (dly_reset_ne j t ht p q f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨j,v,hv,rfl⟩
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_reset_ne p q v hv f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_reset_ne p q v hv f j face).elim

theorem star_reset_block (p : Parity) (q : Tile.Construction.Passes.Lift.Lft1Control.State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none)
    (f : Fin 4) (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u (rot f ym) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p q))) :
    SameBlock u := by
  obtain ⟨j,hj⟩ := Dead.star_owner p q hdead f u hu (rot f ym) face
  exact f_reset_block j u hj p q f face

theorem source_guard_face
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    ∀ (d : Direction 3) (en : Tile.Construction.Passes.Lift.Lift1J.Ent), en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w →
      Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
          Tile.Construction.Passes.Lift.Lift1J.readGuardC b →
      en.t d = none ∨ en.t d = some (.branch (!b)) := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem stationCk_output (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (b final : Bool) :
    ∀ (pred : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        (L : List Tile.Construction.Passes.Lift.Lift1J.Ent),
      Tile.Construction.Passes.Lift.Lift1J.stationCk p b final pred L = true →
      ∀ en ∈ L, ∀ d : Direction 3, ∀ l : Tile.Construction.Passes.Lift.Lift1J.LL,
        en.t d = some l → d ≠ en.ind →
        (∃ n ∈ L, d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1J.inLab n) ∨
        (d = Tile.Construction.Passes.Lift.Lift1J.exitDir final ∧ l =
            Tile.Construction.Passes.Lift.Lift1J.exitLab final) ∨
        Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
            Tile.Construction.Passes.Lift.Lift1J.readGuardC b ∨
        Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
            Tile.Construction.Passes.Lift.Lift1J.exitGuardC final
  | _, [], _, en, hen, _, _, _, _ => by simp at hen
  | pred, [a], hck, en, hen, d, l, hl, hne => by
      have hen : en = a := List.mem_singleton.mp hen
      subst en
      simp only [Tile.Construction.Passes.Lift.Lift1J.stationCk,
          Tile.Construction.Passes.Lift.Lift1J.stepOK, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hck
      obtain ⟨⟨_, _⟩, ⟨⟨⟨_, hout⟩, _⟩, hall⟩⟩ := hck
      have hh := hall d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
        ne_eq, Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil,
        Bool.or_false] at hh
      rcases hh with (((he | ⟨he, _⟩) | ⟨_, hb⟩) | (hg | hg))
      · exact Or.inr (Or.inl ⟨he,
          Option.some.inj (hl.symm.trans (by simpa only [he] using hout))⟩)
      · exact (hne he).elim
      · rw [hl] at hb
        cases hb
      · exact Or.inr (Or.inr (Or.inl hg))
      · exact Or.inr (Or.inr (Or.inr hg))
  | pred, a :: a' :: rest, hck, en, hen, d, l, hl, hne => by
      simp only [Tile.Construction.Passes.Lift.Lift1J.stationCk,
          Tile.Construction.Passes.Lift.Lift1J.stepOK, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, ⟨⟨⟨_, hout⟩, _⟩, hall⟩⟩, hrest⟩ := hck
      rcases List.mem_cons.mp hen with rfl | hen
      · have hh := hall d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
          ne_eq, Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil,
          Bool.or_false] at hh
        rcases hh with (((he | ⟨he, _⟩) | ⟨_, hb⟩) | (hg | hg))
        · exact Or.inl ⟨a', by simp, he,
            Option.some.inj (hl.symm.trans (by simpa only [he] using hout))⟩
        · exact (hne he).elim
        · rw [hl] at hb
          cases hb
        · exact Or.inr (Or.inr (Or.inl hg))
        · exact Or.inr (Or.inr (Or.inr hg))
      · rcases stationCk_output p b final a.c (a' :: rest) hrest en hen d l hl hne with
          ⟨n, hn, hd, hlabel⟩ | he | hg | hg
        · exact Or.inl ⟨n, List.mem_cons_of_mem _ hn, hd, hlabel⟩
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl hg))
        · exact Or.inr (Or.inr (Or.inr hg))

theorem branchEntry_lookup (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    (Tile.Construction.Passes.Lift.Lift1J.ents p b w)[5]? = some (branchEntry b) := by
  cases b <;> rfl

theorem branchEntry_mem (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool) :
    branchEntry b ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w := by
  have hlookup := branchEntry_lookup p b w
  have hi := (List.getElem?_eq_some_iff.mp hlookup).1
  have hvalue := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hlookup)
  rw [← hvalue]
  exact List.getElem_mem hi

theorem branchEntry_inLab (b : Bool) :
    Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry b) = .branch b := by
  cases b <;> rfl

theorem station_output
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hne : d ≠ en.ind) :
    (∃ n ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w,
      d = n.ind.opposite ∧ l = Tile.Construction.Passes.Lift.Lift1J.inLab n) ∨
    (d = zp ∧ l = .lo true 3) ∨
    (d = yp ∧ l = .reset) ∨ l = .branch (!b) := by
  have guard (hg : Tile.Construction.Passes.Out.BtermLiftJ.mv en.c d =
      Tile.Construction.Passes.Lift.Lift1J.readGuardC b) :
      l = .branch (!b) := by
    rcases source_guard_face p b w d en hen hg with hb | hb
    · rw [hl] at hb
      cases hb
    · exact Option.some.inj (hl.symm.trans hb)
  rcases stationCk_output p b false Tile.Construction.Passes.Lift.Lift1J.parentC _
      ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ck false) en hen d l hl hne with
          hn | he | hg | hg
  · exact Or.inl hn
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inr (guard hg)))
  · rcases stationCk_output p b true Tile.Construction.Passes.Lift.Lift1J.parentC _
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ck true) en hen d l hl hne with
        hn | he | hg' | hg'
    · exact Or.inl hn
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr (guard hg')))
    · have bad := hg.symm.trans hg'
      norm_num [Tile.Construction.Passes.Lift.Lift1J.exitGuardC] at bad

theorem nonprivate_output_dir
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b w)
    (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hne : d ≠ en.ind)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false) :
    d = (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite := by
  rcases ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).ent en hen).2 d with
      hb | hi | ⟨l', hl', hcases⟩
  · rw [hl] at hb
    cases hb
  · exact (hne hi).elim
  · have heq : l = l' := Option.some.inj (hl.symm.trans hl')
    subst l'
    rcases hcases with ⟨hpriv, _⟩ | ⟨_, hd⟩
    · rw [hp] at hpriv
      cases hpriv
    · exact hd

theorem station_rot_opposite (f : Fin 4) (d : Direction 3) :
    rot f d.opposite = (rot f d).opposite :=
  rot_opp f d

theorem station_lift_mem
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s :
        Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_left _
    (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p s b en hen)

theorem station_lift_route_mem
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (k :
        Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _
    (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem p k en hen)

theorem lift_lu_mem (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu ∈
        Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  obtain ⟨en, head, _, tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
        (Tile.Construction.Passes.Lift.Lft1Control.written s false)).head
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s false en =
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile, tile,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  rw [← full]
  exact station_lift_mem p s false en (List.mem_of_mem_head? head)

theorem lift_lu_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    starInventory.fibre (rot f zm)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p s 3)))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          s false .lu)} := by
  obtain ⟨en, head, cell, tile⟩ :=
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p false
        (Tile.Construction.Passes.Lift.Lft1Control.written s false)).head
  have direction := station_head_input p false _ en head cell
  have label : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.tag p s false
      (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell (.lo p s 3) := by
    rw [Tile.Construction.Passes.Lift.Lift1J.inLab, tile, direction]
    rfl
  have full : Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s false en =
      Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s false .lu := by
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile, tile,
        Tile.Construction.Passes.Lift.Lift1J.readerTile_eq]
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s false
      en
    (List.mem_of_mem_head? head) f
  rw [direction, label, full] at h
  exact h

theorem station_tail_head_member :
    Tile.Construction.Passes.Lift.Lift1RouteJ.headE Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
      Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE := by
  have first : Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT ∈
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT := by
    cases shape : Tile.Construction.Passes.Lift.Lift1RouteJ.eT with
    | nil => exact (Tile.Construction.Passes.Lift.Lift1RouteJ.eT_ne shape).elim
    | cons a rest =>
        simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.headE, List.headD_cons,
            List.mem_cons_self]
  simp only [Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.actualE,
      List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl first)))

theorem lift_tail_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    starInventory.fibre (rot f ym)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k))) =
      {Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k
            (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
            Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route p k _
    station_tail_head_member f
  rw [show (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
      Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind = ym by rfl,
    show Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT) =
      .resetStart by rfl] at h
  exact h

theorem copy_tail_fibre (f : Fin 4) (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (j : Fin 2) (mu : Bool) :
    starInventory.fibre (rot f ym)
      (some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)))) =
      {Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))} := by
  have h := Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route p j mu _
    station_tail_head_member f
  rw [show (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
      Tile.Construction.Passes.Lift.Lift1RouteJ.eT).ind = ym by rfl,
    show Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
        Tile.Construction.Passes.Lift.Lift1RouteJ.eT) =
      .resetStart by rfl] at h
  exact h

theorem lift_station_result
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s :
        Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1J.spellG
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b l)))) :
    SameBlock u := by
  rcases station_output p b _ en hen d l hl he with
      ⟨n, hn, hd, hlabel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b n)
      (station_lift_mem p s b n hn) n.ind
      (Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab n))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s b n hn f)
          face
  · rw [← station_rot_opposite] at face
    change u (rot f zm) = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p (Tile.Construction.Passes.Lift.Lft1Control.step s b) 3))) at face
    exact fibre_block f
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          (Tile.Construction.Passes.Lift.Lft1Control.step s b) false .lu)
      (lift_lu_mem p (Tile.Construction.Passes.Lift.Lft1Control.step s b)) zm
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p (Tile.Construction.Passes.Lift.Lft1Control.step s b) 3)) u hu
      (lift_lu_fibre f p (Tile.Construction.Passes.Lift.Lft1Control.step s b)) face
  · rw [← station_rot_opposite] at face
    change u (rot f ym) = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p
          (Tile.Construction.Passes.Lift.Lft1Control.step s b) .reset))) at face
    cases hk : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Lift.Lft1Control.step s b) with
    | none =>
        exact star_reset_block p (Tile.Construction.Passes.Lift.Lft1Control.step s b) hk f u hu face
    | some key =>
        rw [Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ key hk] at face
        exact fibre_block f
          (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p key
              (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
              Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
          (station_lift_route_mem p key _ station_tail_head_member) ym
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p key) u hu (lift_tail_fibre f p key)
              face
  · have hd : d = (branchEntry (!b)).ind.opposite := by
      simpa only [Tile.Construction.Passes.Lift.Lift1J.dirF, branchEntry] using
        nonprivate_output_dir p b _ en hen d (.branch (!b)) hl he rfl
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
            (.branch (!b))) =
          Tile.Construction.Passes.Lift.Lift1J.spellG
            (Tile.Construction.Passes.Lift.Lift1J.tag p s (!b)
                (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b)))) := by
      rw [branchEntry_inLab]
      rfl
    rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    have hn := branchEntry_mem p (!b) (Tile.Construction.Passes.Lift.Lft1Control.written s (!b))
    exact fibre_block f (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s (!b)
        (branchEntry (!b)))
      (station_lift_mem p s (!b) _ hn) (branchEntry (!b)).ind
      (Tile.Construction.Passes.Lift.Lift1J.spellG
        (Tile.Construction.Passes.Lift.Lift1J.tag p s (!b)
            (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b))))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station p s (!b) _ hn f)
          face

theorem copy_station_result
    (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (j : Fin 2) (mu b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b b)
    (f : Fin 4) (d : Direction 3) (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (he : d ≠ en.ind)
    (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
          Tile.Construction.Passes.Lift.CopyFamily.identityState b l)))) :
    SameBlock u := by
  rcases station_output p b b en hen d l hl he with
      ⟨n, hn, hd, hlabel⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p j mu b n)
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu b n hn))
      n.ind (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
        (Tile.Construction.Passes.Lift.Lift1J.tag p
            Tile.Construction.Passes.Lift.CopyFamily.identityState b
            (Tile.Construction.Passes.Lift.Lift1J.inLab n))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p j mu b n hn f)
          face
  · rw [← station_rot_opposite] at face
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState b (.lo true 3)) =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
              (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3)) := by
      simp only [Tile.Construction.Passes.Lift.Lift1J.tag,
          Tile.Construction.Passes.Lift.Lift1J.tag',
          Tile.Construction.Passes.Lift.CopyFamily.identity_step]
      rfl
    rw [hlabel] at face
    exact fibre_block f (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p j mu)
        (copy_lu_mem p j mu) zm
      (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
            (.lo p Tile.Construction.Passes.Lift.CopyFamily.identityState 3))) u hu
      (copy_lu_fibre f p j mu) face
  · rw [← station_rot_opposite] at face
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu (Tile.Construction.Passes.Lift.Lift1J.tag
            p Tile.Construction.Passes.Lift.CopyFamily.identityState b .reset) =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
            (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D) := by
      change Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.spellG
          (.rdr p (Tile.Construction.Passes.Lift.Lft1Control.step
              Tile.Construction.Passes.Lift.CopyFamily.identityState b) .reset)) = _
      rw [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.Lift1J.final_reset_spell p _ .D
            Tile.Construction.Passes.Lift.PaintLiftCopy.identity_key]
    rw [hlabel] at face
    exact fibre_block f
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copyRouteTile p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.headE
          Tile.Construction.Passes.Lift.Lift1RouteJ.eT))
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem p j mu _
            station_tail_head_member))
      ym (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lft1Route.resetStart p .D)) u hu
      (copy_tail_fibre f p j mu) face
  · have hd : d = (branchEntry (!b)).ind.opposite := by
      simpa only [Tile.Construction.Passes.Lift.Lift1J.dirF, branchEntry] using
        nonprivate_output_dir p b b en hen d (.branch (!b)) hl he rfl
    have hlabel :
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState b (.branch (!b))) =
        Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
          (Tile.Construction.Passes.Lift.Lift1J.tag p
              Tile.Construction.Passes.Lift.CopyFamily.identityState (!b)
            (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b)))) := by
      rw [branchEntry_inLab]
      rfl
    rw [hd, ← station_rot_opposite, Direction.opposite_opposite, hlabel] at face
    have hn := branchEntry_mem p (!b) (!b)
    exact fibre_block f (Tile.Construction.Passes.Lift.LftCopyGrammar.copyStationTile p j mu (!b)
        (branchEntry (!b)))
      (Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem p j mu (!b) _
            hn))
      (branchEntry (!b)).ind (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu
        (Tile.Construction.Passes.Lift.Lift1J.tag p
            Tile.Construction.Passes.Lift.CopyFamily.identityState (!b)
          (Tile.Construction.Passes.Lift.Lift1J.inLab (branchEntry (!b))))) u hu
      (Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station p j mu (!b) _ hn
          f) face

theorem Native.outputs (a : Native) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (e : Direction 3) (L : String)
    (source : Tile.Construction.Frames.Frozen.tile f a.tile e = some L)
    (neighbour : u e.opposite = some L)
    (he : e ≠ rot f a.dir) :
    SameBlock u ∨ TRVChild u e := by
  let d : Direction 3 := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val)).symm e
  have hd : rot f d = e := Equiv.apply_symm_apply _ e
  have he' : d ≠ a.dir := by
    intro same
    exact he (hd.symm.trans (congrArg (rot f) same))
  rw [Tile.Construction.Frames.Frozen.tile_apply] at source
  obtain ⟨base, native, label⟩ := Option.map_eq_some_iff.mp source
  change a.tile d = some base at native
  have receiver : u (rot f d).opposite = some (Tile.Construction.Frames.Frozen.label f base) := by
    rw [hd, label]
    exact neighbour
  have result : SameBlock u ∨ TRVChild u (rot f d) := by
    cases a with
    | liftStation p s b en hen =>
      change Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en d =
          some base at native
      rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at native
      change ((en.t d).map (tag p s b)).map spellG = some base at native
      rw [Option.map_map] at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact Or.inl (lift_station_result p s b en hen f d l hl he' u hu receiver)
    | liftRoute p key en hen =>
      change (en.t d).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key) =
          some base at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact lift_route_output p key en hen f d l hl he' u hu receiver
    | copyStation p pass mu b en hen =>
      change ((en.t d).map (tag p identityState b)).map (spellG2 pass mu) =
        some base at native
      rw [Option.map_map] at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact Or.inl (copy_station_result p pass mu b en hen f d l hl he' u hu receiver)
    | copyRoute p pass mu en hen =>
      change (en.t d).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu)) =
        some base at native
      obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp native
      exact copy_route_output p pass mu en hen f d l hl he' u hu receiver
  simpa only [hd] using result

/-- The row-22 cone block, on every original family tile in every frame. -/
theorem lftCopy_case (s : Src) : Case s := by
  apply case_of_outputs
  intro u e hu hpos he
  obtain ⟨L,h1,h2⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨a,ha⟩ := Native.of_member s.2.val s.2.property
  have oriented : OrientedBy RecvLft s.2.val a.dir := by
    rw [ha]
    exact a.oriented
  have hi := input_eq_of_oriented s a.dir oriented
  exact Native.outputs a s.1 u hu e L
    (by simpa only [tileRaw,ha] using h1) h2
    (by simpa only [hi] using he)

/-- The row-22 cone block on every original family tile in every frame. -/
theorem case (s : Src) : Case s := lftCopy_case s

end Tile.Construction.Orientation.Lft



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Contact of a LIFT/COPY source: the input, a source of the block, or the block's external
TRAVEL reader child. -/
theorem lft_contact (s : Tile.Construction.Orientation.Lft.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.lft s)) u e) :
    e = input (.lft s) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      Tile.Construction.Orientation.Lft.TRVChild u e := by
  rcases Tile.Construction.Orientation.Lft.case s u e hu hpos with h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.lft s', ht, hi⟩)
  · exact Or.inr (Or.inr hT)

end Tile.Construction.Orientation.OrientationCertificate



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- LIFT/COPY's first TRAVEL reader is the full DELAY block's TRAVEL LU source. -/
theorem lftTrvChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Lft.TRVChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨f, p, mu, ht, hd⟩ := h
  cases mu
  · exact ⟨.base (.delayFull (.travelLU f .D p)), ht, hd⟩
  · exact ⟨.base (.delayFull (.travelLU f .T p)), ht, hd⟩

theorem lft_case_proof (s : Tile.Construction.Orientation.Lft.Src) : SumCase (.base (.lft s)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.lft_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hT
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (lftTrvChild_src u e hT)

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (s : Tile.Construction.Orientation.Lft.Src),
    SumCase (.base (.lft s)) :=
  @Tile.Construction.Orientation.Closure.lft_case_proof
end
