-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:02:07.378457+00:00
-- url     : https://prove2.me/submissions/3c0c7411-7101-401b-abfc-890eed554ddc

import Theorems.hex_cd.hex_45.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_StructuralForeign_seam_source
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_86.hex_4f.Thm_Tile_Construction_Passes_Lift_Lft1ComponentOrient_recvL_fun
import Theorems.hex_6e.hex_71.Thm_Tile_Construction_Passes_Delay_SpellFaithful2_spellG_inj
import Theorems.hex_56.hex_31.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_lift_route_mem
import Theorems.hex_da.hex_81.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_strTile_mem_station
import Theorems.hex_76.hex_14.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_station_mem
import Theorems.hex_91.hex_54.Thm_Tile_Construction_Passes_Tdm_CrossOrient_LftClean_receiving
import Theorems.hex_54.hex_ff.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_functional
import Theorems.hex_09.hex_69.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_Colour_station_inj
import Theorems.hex_20.hex_ec.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_nodup_all
import Theorems.hex_23.hex_66.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_RouteDomain_RouteFace_not_shear_launch
import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_5f.hex_75.Thm_Tile_Construction_Passes_Lift_PaintLiftCopy_copy_pass_eq
import Theorems.hex_28.hex_aa.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceNamespace_regular_free
import Theorems.hex_f7.hex_95.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_faces_all
import Theorems.hex_f0.hex_b5.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_StructuralForeign_z10b_source
import Theorems.hex_75.hex_58.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceNamespace_stemIn_of_check
import Theorems.hex_54.hex_6e.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceNamespace_copy_station_head
import Theorems.hex_be.hex_e9.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceNamespace_copy_route_head
import Theorems.hex_dd.hex_f1.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceNamespace_lift_route_head
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Theorems.hex_34.hex_8e.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_StructuralForeign_q6e_source
import Theorems.hex_1b.hex_c6.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_baseWord_good
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_29.hex_0f.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_safe
import Theorems.hex_12.hex_63.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_lftFamily_oriented
import Theorems.hex_f8.hex_7a.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceSeparation_old_station_copy_route_ne
import Theorems.hex_c6.hex_7f.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceSeparation_copy_station_route_ne
import Theorems.hex_e1.hex_fe.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeReflection_copy_route
import Theorems.hex_a0.hex_4e.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceSeparation_old_copy_station_ne
import Theorems.hex_fa.hex_17.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_NativeReflection_lift_route
import Theorems.hex_82.hex_99.Thm_Tile_Construction_Travel_TrvComponentOrient_trv_oriented
import Theorems.hex_4f.hex_cf.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_lift_route_cases
import Theorems.hex_d0.hex_98.Thm_Tile_Construction_Passes_Lift_LftCopyReceiver_SourceMembership_copy_cases
import Theorems.hex_6b.hex_be.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_route_hit
import Theorems.hex_88.hex_e4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_station_M
import Theorems.hex_36.hex_cc.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_paint_routeWord
import Theorems.hex_58.hex_a9.Thm_Tile_Construction_Intake_DeliveryPrefixStock_lft_mem_star
import Theorems.hex_2b.hex_cd.Thm_Tile_Construction_Passes_Out_BtermLiftContact_copy_route_label_ne_initial
import Theorems.hex_16.hex_21.Thm_Tile_Construction_Passes_Out_BtermLiftContact_copy_station_label_ne_initial
import Theorems.hex_ca.hex_f0.Thm_Tile_Construction_Passes_Lift_Lft1StationOrient_stationTile_cases
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Aesop.Search.Queue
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
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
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
import Mathlib.Algebra.Star.Basic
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
import Mathlib.Data.List.Monad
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
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.Range
import Std.Data.String.ToNat
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.Sets
import Init.Data.Nat.Internal.Linear
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.List.Infix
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
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Data.Nat.Nth
import Batteries.Tactic.OpenPrivate
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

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

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.FaceSupport
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- A serial face uses its incoming label, a bounded internal edge, or final port. -/
theorem serial_property_bounded (P : Label → Prop)
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : Label) (edge : Nat → Label) (last : Option (Direction 3 × Label))
    (hi : P incoming) (he : ∀ n, n + 1 < xs.length → P (edge n))
    (hl : ∀ d g, last = some (d,g) → P g)
    (i : Fin xs.length) (d : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge last i d = some g) : P g := by
  by_cases hin : d = Tile.Construction.Passes.Fan.StructuralGuide.toward (point xs i)
      (prior xs producer i)
  · simp only [serialTile,hin,if_true] at hf
    by_cases hz : i.val = 0
    · simp only [hz,if_true,Option.some.injEq] at hf
      exact hf ▸ hi
    · simp only [hz,if_false,Option.some.injEq] at hf
      rw [← hf]
      apply he
      have := i.isLt
      omega
  · simp only [serialTile,hin,if_false] at hf
    by_cases hn : i.val + 1 < xs.length
    · simp only [dif_pos hn] at hf
      split_ifs at hf
      cases hf
      exact he i.val hn
    · simp only [dif_neg hn] at hf
      cases hlast : last with
      | none => simp [hlast] at hf
      | some dl =>
        rcases dl with ⟨e,a⟩
        simp only [hlast] at hf
        split_ifs at hf
        cases hf
        exact hl e g hlast

end Tile.Construction.Passes.Delay.StructuralRouteDomain

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FaceSupport

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteDomain

theorem prefixFinal_implemented (μ : Mode) (p : Parity) (k : DKey)
    (d : Direction 3) (g : Label) (h : prefixFinal μ p k = some (d,g)) : Implemented g := by
  cases k with
  | idle phase => cases h; trivial
  | deposit phase bit first final => cases final <;> cases h <;> trivial
  | dormant => cases h

/-- Each route role is built only from implemented constructors. Geometry and
control validity are irrelevant to this all-face constructor invariant. -/
theorem role_implemented (μ : Mode) (p : Parity) (k : DKey)
    (r : Role k) (d : Direction 3) (g : Label) (hf : roleTile μ p k r d = some g) :
    Implemented g := by
  cases r with
  | «prefix» i =>
      simp only [roleTile,prefixTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; cases k <;> trivial
      · exact prefixFinal_implemented μ p k
  | tailFork hc =>
      simp only [roleTile,tailForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | lowerFirst hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | lowerMiddle hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial
  | west hc i =>
      simp only [roleTile,Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at hf
      cases h : Tile.Construction.Passes.Delay.West.westTile μ p k i d <;>
        simp only [h,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at hf
      subst g; trivial
  | middleFork hc =>
      simp only [roleTile,middleForkTile] at hf
      split_ifs at hf <;> cases hf <;> trivial
  | head hc i =>
      simp only [roleTile,headTile] at hf
      apply serial_property_bounded Implemented _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n hn; trivial
      · intro e a h; cases h; trivial

/-- Every actual operational tile face belongs to an implemented label class. -/
theorem source_implemented (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock) (d : Direction 3)
    (g : Label) (hf : t d = some g) : Implemented g := by
  rcases (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · cases g <;> try trivial
    rename_i μ p k port
    exact False.elim (Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden d
      (.excursion μ p k port) t hs hf)
  · obtain ⟨⟨⟨μ,p,s⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf s.val) r = t at heq
    rw [← heq] at hf
    exact role_implemented μ p (keyOf s.val) r d g hf

end Tile.Construction.Passes.Delay.FaceSupport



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

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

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

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

theorem spellG2_tag (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (p : Parity) (s : State) (b : Bool)
        (l : LL) :
    spellG2 j mu (tag p s b l) =
      spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ baseL p s b) l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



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

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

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

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove relabel_relabel ents exitCell exitTile t0Tile routeG allShapes readerTileL liftDriver tx lastOf)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU)

noncomputable section

theorem copyBase_ne (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : l ≠ .launch) :
    copyBase p j mu l = copySpell j mu (baseR p .D l) := by
  cases l <;> first | rfl | exact absurd rfl hl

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

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

end CBP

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

end Tile.Construction.Seed.RootedNative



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

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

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

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem shallow_of_B {l : LR} (h : shallowB l = true) : Shallow l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
  case shear =>
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | trivial | exact absurd h (by simp [shallowB, notShearB])
  all_goals first | trivial | exact absurd h (by simp [shallowB])

/-- Every face label of the fixed local route blocks is shallow (fixed blocks, not a stock). -/
theorem allE_shallowB : (allE.all fun en =>
    (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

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

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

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

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tag_canon (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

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

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook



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

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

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

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG recv_in dirG_tag_nonpriv allShapes inFace_some spellG_comp_tag Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapes p b (written s b)).ent en hen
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
      · rw [hln, (recv_in p s b (allShapes p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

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

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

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

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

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

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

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

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guide_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

theorem rst_c7 (p : Parity) (k : RouteKey) : Char7 'r'
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Route.resetStart]; simp []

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

theorem keyName_notBr (k : RouteKey) : NotBr (routeKeyName k) ∧ (routeKeyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : RouteKey) (base : String) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem launch_notBr (p : Parity) (k : RouteKey) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases k
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)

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

/-- A base (non-shear) route label: keyed, the launch, or the reset start. -/
theorem base_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) := by
  cases l with
  | resetStart => exact Or.inr ⟨rfl, rfl⟩
  | launch => exact Or.inl (launch_notBr p k)
  | shear l k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact Or.inl (keyed_notBr k _)

/-- The classes of a shallow LIFT_1 route label. -/
theorem route_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) ∨
    (∃ x n, spellR p k l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n ∧
      (NotBr x ∨ x = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k)) := by
  cases l with
  | shear l' n =>
    refine Or.inr (Or.inr ⟨spellR p k l', n, rfl, ?_⟩)
    rcases base_class p k l' hl with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  | missing => exact (hl : False).elim
  | resetStart => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | launch => exact Or.inl (launch_notBr p k)
  | _ => exact Or.inl (keyed_notBr k _)

/-- Equal shear labels have equal crossed labels. -/
theorem shear_split {x y : String} {k k' : ℕ}
    (h : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k =
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel y k') : x = y := by
  have h' := congrArg String.toList h
  have h2 : ("c43-r1-shear[lft,".toList ++ x.toList) ++ ',' :: (Nat.toDigits 10 k ++ [']']) =
      ("c43-r1-shear[lft,".toList ++ y.toList) ++ ',' :: (Nat.toDigits 10 k' ++ [']']) := by
    dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h'
    simpa [] using h'
  have h3 := (Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k k' h2).1
  exact String.toList_inj.mp (List.append_cancel_left h3)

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

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

theorem of_trv {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Tile.Construction.Travel.TrvLabelDir.RecvDir T i := h

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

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

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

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

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq face_out face_canon)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem station_oriented (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) : OrientedBy RecvL (strTile p s b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b (written s b)).ent en hen).1
    have hγ' : γ = tag p s b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact Or.inl ⟨_, face_canon p s b en hen en.ind _ (by simp only [relabel, hin,
      Option.map_some]), rfl, (recv_in p s b (allShapes p b (written s b)) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out p s b en hen e γ hγ he
    refine Or.inl ⟨γ, face_canon p s b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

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

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq roleTile tail0Tile inR trv_oriented inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq not_endsBr_notBr)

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

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem noHot_nat (n : Nat) : NoHot (toString n) := by
  intro c hc
  have hd : c.isDigit = true :=
    Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst c
    exact (by decide : ('L' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('T' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('~' : Char).isDigit ≠ true) hd

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn noStartIn_of_noByte noStartIn_append noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

theorem replace_state (S K S' : String) (w : List Piece) (hw : GoodW w)
    (hS0 : 0 < S.toByteArray.size) (hSb : S.toByteArray[0]'hS0 = 76)
    (hK : 0 < K.utf8ByteSize ∧ NoStartIn K S) :
    (renderW S K w).replace S S' = renderW S' K w := by
  have hSne : S ≠ "" := by rintro rfl; simp at hS0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s S := fun s hs =>
    noStartIn_of_noByte hS0 (by simpa only [hSb] using hs)
  rw [renderW, replace_chunks S S' hSne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr]
    | key => simp [pieceStr, ne_of_noStartIn hS0 hK.2]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hS0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inl rfl
    | key => exact Or.inr hK
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem replace_key (S K K' : String) (w : List Piece) (hw : GoodW w)
    (hK0 : 0 < K.toByteArray.size) (hKb : K.toByteArray[0]'hK0 = 76)
    (hS : 0 < S.utf8ByteSize ∧ NoStartIn S K) :
    (renderW S K w).replace K K' = renderW S K' w := by
  have hKne : K ≠ "" := by rintro rfl; simp at hK0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s K := fun s hs =>
    noStartIn_of_noByte hK0 (by simpa only [hKb] using hs)
  rw [renderW, replace_chunks K K' hKne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr, ne_of_noStartIn hK0 hS.2]
    | key => simp [pieceStr]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hK0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inr hS
    | key => exact Or.inl rfl
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem passName_noKey (j : Pass) :
    0 < (Tile.Construction.Passes.Lift.CopyFamily.passName j).utf8ByteSize ∧
      NoStartIn (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey := by
  constructor
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    have h : 0 < ("LFT." : String).utf8ByteSize := by decide
    simp only [String.utf8ByteSize_append]
    omega
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    apply noStartIn_append (by decide : 0 < oldKey.toByteArray.size) (by decide)
    exact noByte_toString 76 (by decide) _

theorem copySpell_word (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu (renderW oldState oldKey w) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w ++
        "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  change ((renderW oldState oldKey w).replace oldState
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)).replace
    oldKey (Tile.Construction.Passes.Lift.CopyFamily.passKey j) ++ "~" ++
        Tile.Construction.Passes.Lift.CopyFamily.modeName mu = _
  rw [replace_state oldState oldKey (Tile.Construction.Passes.Lift.CopyFamily.passName j) w hw
      (by decide) (by decide) ⟨by decide, by decide⟩,
    replace_key (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey
        (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w hw
      (by decide) (by decide) (passName_noKey j)]

theorem identity_source :
    Tile.Construction.Passes.Lift.Lft1Control.sourceStateName identityState = oldState := rfl

theorem identity_reset :
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell identityState = oldKey := rfl

theorem baseL_word (p : Parity) (b : Bool) (l : LL) :
    Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l =
        renderW oldState oldKey (baseWord p b l) := by
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL, baseWord, stateWord, transitionWord,
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionOf, renderW, pieceStr, List.map] <;>
    simp only [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.CopyFamily.identity_written,
      ite_self, identity_source, identity_reset, concat_cons, concat_nil,
      String.append_empty, String.empty_append, String.append_assoc]

theorem concat_append (u v : List String) : concat (u ++ v) = concat u ++ concat v := by
  induction u with
  | nil => simp only [List.nil_append, concat_nil, String.empty_append]
  | cons s u ih =>
      simp only [List.cons_append, concat_cons, ih, String.append_assoc]

theorem paint_append (u v : List Atom) :
    paintWord (u ++ v) = paintWord u ++ paintWord v := by
  simp only [paintWord, List.map_append, concat_append]

theorem paint_txt (s : String) : paintWord [.txt s] = s := by
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell, String.append_empty]

theorem paint_atoms (j : Pass) (w : List Piece) :
    paintWord (w.map (toAtom j)) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w := by
  have h : atomSpell ∘ toAtom j =
      pieceStr (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
    funext a
    cases a <;> rfl
  simp only [paintWord, renderW, List.map_map, h]

theorem paint_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    paintWord (copyAtoms j mu w) = Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (renderW oldState oldKey w) := by
  rw [copySpell_word j mu w hw, copyAtoms, paint_append, paint_atoms]
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell,
    String.append_empty, String.append_assoc]

theorem paint_shearWord (w : List Atom) (k : Nat) :
    paintWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (paintWord w)
        k := by
  rw [shearWord, paint_append, paint_append, paint_txt, paint_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]

theorem paint_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (copyAtoms j mu (baseWord p b l)) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l) := by
  rw [baseL_word]
  exact paint_copyAtoms j mu _ (baseWord_good p b l)

theorem paint_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (stationWord p j mu b l) =
      Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
            Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l := by
  induction l <;>
    simp only [stationWord, paint_shearWord, paint_txt, paint_baseAtoms,
      Tile.Construction.Passes.Lift.Lift1J.spellW, Function.comp_apply, *]

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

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

theorem RouteFace_shallow {l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR} (h : RouteFace l) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen e l he

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG allShapes inFace_some inLab recv_in spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem station_oriented (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    OrientedBy RecvCopy (copyStationTile p j mu b en) en.ind := by
  have hen' : en ∈ ents p b
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b) := by
    simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen
  constructor
  · intro L h
    change (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t
        en.ind).map
      (spellG2 j mu) = some L at h
    obtain ⟨gamma, hgamma, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b)).ent en hen').1
    have heq : gamma = tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b
        (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hgamma
      exact hgamma.symm
    refine Or.inl ⟨p, j, mu, b, gamma, ⟨en, hen, en.ind, hgamma⟩, rfl, ?_⟩
    rw [heq]
    exact (recv_in p Tile.Construction.Passes.Lift.CopyFamily.identityState b
      (allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b))
      en hen').2
  · intro e L h he
    change (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t e).map
      (spellG2 j mu) = some L at h
    obtain ⟨gamma, hgamma, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1StationOrient.face_out p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b
      en hen' e gamma hgamma he
    refine Or.inl ⟨p, j, mu, b, gamma, ⟨en, hen, e, hgamma⟩, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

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

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem trv_nat_noL (n : Nat) : 'L' ∉ (toString n).toList := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' (by simpa using h)
  simp at hd

theorem trv_digits_noL (n : Nat) : 'L' ∉ Nat.toDigits 10 n := by
  intro h
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'L' h
  simp at hd

theorem trv_parity_noL (p : Tile.Construction.Passes.Delay.Control.Parity) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList := by
  cases p <;> decide

theorem trv_bit_noL (b : Bool) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList := by
  cases b <;> decide

theorem trv_store_noL (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem trv_key_noL (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvKey.keyName k).toList := by
  cases k <;> decide

theorem trv_name_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvControl.sourceStateName s).toList := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases Tile.Construction.Travel.TrvControl.stateName s with n | μ | k
  · simp [Tile.Construction.Travel.TrvControl.renderStateName, String.toList_append,
      trv_nat_noL, trv_digits_noL]
  · have header : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
      (.header μ)).toList := by
      cases μ <;> decide
    exact header
  · cases k with
    | live k =>
      simp [Tile.Construction.Travel.TrvControl.renderStateName,
          Tile.Construction.Travel.TrvControl.renderFinalKey,
        String.toList_append, trv_key_noL]
    | dormantBad =>
      have bad : 'L' ∉ (Tile.Construction.Travel.TrvControl.renderStateName
          (.final .dormantBad)).toList := by
        decide
      exact bad

theorem noL_not_mem {s : String} (h : NoL s) : 'L' ∉ s.toList := h

theorem noL_append {s t : String} (hs : NoL s) (ht : NoL t) : NoL (s ++ t) := by
  simpa only [NoL, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem noL_ite (P : Prop) [Decidable P] {s t : String} (hs : NoL s) (ht : NoL t) :
    NoL (if P then s else t) := by split <;> assumption

theorem noL_name (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvControl.sourceStateName s) := trv_name_noL s

theorem noL_parity (p : Tile.Construction.Passes.Delay.Control.Parity) :
    NoL (Tile.Construction.Travel.TrvSpelling.paritySpell p) := trv_parity_noL p

theorem noL_bit (b : Bool) : NoL (Tile.Construction.Travel.TrvSpelling.bitSpell b) :=
    trv_bit_noL b

theorem noL_store (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    NoL (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := trv_store_noL e

theorem noL_nat (n : Nat) : NoL (toString n) := trv_nat_noL n

theorem noL_key (k : Tile.Construction.Travel.TrvKey.Key) :
    NoL (Tile.Construction.Travel.TrvKey.keyName k) := trv_key_noL k

attribute [local irreducible] NoL

theorem noL_scoped (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    NoL (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
              | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
              | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem noL_tuple (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    NoL (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple,
      Tile.Construction.Travel.TrvSpelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
              | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
              | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem noL_northBase (s : String) (hs : NoL s) :
    NoL (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                     | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                           first
                                               | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                               | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                               | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem trv_north_noL (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.northPortSpell g).toList := by
  apply noL_not_mem
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply noL_northBase
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_guide_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g).toList := by
  apply noL_not_mem
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                                                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                                                                                     first
                                                                                                         | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                                                                                         | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                                                                                         | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                                                                                         | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_resetToken_noL (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s).toList := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases h : Tile.Construction.Travel.TrvControl.finalKey s with
  | none => simp [String.toList_append, trv_name_noL]
  | some k =>
    cases k with
    | live k => exact trv_key_noL k
    | dormantBad => change 'L' ∉ ("dormant-bad" : String).toList; decide

theorem trv_reset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    'L' ∉ (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s).toList := by
  have hs : NoL (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
    unfold NoL
    exact trv_resetToken_noL s
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                                     | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                                     | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                                           first
                                               | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                                               | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                                               | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                                               | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))

theorem trv_station_noL (γ : Tile.Construction.Travel.J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true) :
    'L' ∉ (Tile.Construction.Travel.J.spellG γ).toList := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class γ hγ with
    ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨_, p, s, hg⟩ <;> rw [hg]
  · exact trv_north_noL g
  · exact trv_guide_noL p s g
  · exact trv_reset_noL p s

theorem trv_routeReset_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
              | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                        | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                        | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_port_noL (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (pi : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : pi ≠ .launch) : 'L' ∉ (Tile.Construction.Travel.J.portSpell p k pi).toList := by
  apply noL_not_mem
  cases pi <;> (try cases ‹Tile.Construction.Family.SelectKeyedRoute.Phase›) <;>
    (try exact (hp rfl).elim) <;>
    dsimp only [Tile.Construction.Travel.J.portSpell, Function.comp_apply,
        Tile.Construction.Travel.J.portRL,
      Tile.Construction.Travel.J.spellRL, Tile.Construction.Travel.TrvRoute.tailEdge,
          Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
          Tile.Construction.Travel.TrvRoute.keyed]
  all_goals
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
            first
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
                | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
                | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                      first
                          | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                          | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                          | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                          | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

theorem trv_tdnLaunch_noL (p : Tile.Construction.Passes.Delay.Control.Parity) (n : Nat) :
    'L' ∉ (Tile.Construction.Travel.TrvRoute.tdnLaunch p n).toList := by
  apply noL_not_mem
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
          first
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_scoped _ _
              | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_tuple _
              | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FReceivingCompat Tile.Geometry Tile.Checker.TreeStock Tile.Construction.Travel.TrvLabelDir Tile.Construction.Travel.TrvStationOrient in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Family.FReceivingCompat.noL_append
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_nat _
                        | with_reducible apply @Tile.Construction.Family.FReceivingCompat.noL_ite
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_name _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_parity _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_bit _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_store _
                        | with_reducible exact Tile.Construction.Family.FReceivingCompat.noL_key _
                        | simp [Tile.Construction.Family.FReceivingCompat.NoL]))))))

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

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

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

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm recvTdm_safe)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_safe)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

attribute [local irreducible] Avoid

/-- The actual TRAVEL launch into TDM is received by the original first LU. -/
theorem trv_tdm_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.tdmLaunch p mu) zm := by
  refine Or.inl ⟨0,Tile.Construction.Travel.TrvRoute.tdmMode mu,
    .rdr 0 (Tile.Construction.Travel.TrvRoute.boolParity p) (.lo false 3),rfl,?_,rfl⟩
  rfl

/-- The actual TRAVEL DELAY launch is also the final TDM gate's launch.
The reference LU supplies its direction, not physical TDM stock membership. -/
theorem trv_delay_launch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    RecvTdm (Tile.Construction.Travel.TrvRoute.delayLaunch p mu) zm := by
  refine Or.inr ⟨2,Tile.Construction.Travel.TrvRoute.tdmMode mu,
      Tile.Construction.Travel.TrvRoute.boolParity p.flip,
    Tile.Construction.Passes.Tdn.RouteJ.luE,Tile.Construction.Passes.Tdn.RouteJ.luE_mem,?_,rfl⟩
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch 2
      (Tile.Construction.Travel.TrvRoute.tdmMode mu)
      (Tile.Construction.Travel.TrvRoute.boolParity p.flip) = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg (by decide : ¬ (2 : Tile.Construction.Passes.Tdm.Core.Pass).val < 2)]
  cases p <;> cases mu <;> rfl

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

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

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Seed.RootedNative (Pre cbp_fill_pre replace_hit replace_keep)

/-- The template branch of `Tile.Construction.Seed.RootedNative.cbp_native_class`: a code with an
existing template spells in the `c43-r1-BF0:` namespace. -/
theorem template_pre (odd : Bool) (l : Label)
    (hlt : l.1 < (if odd then oddTemplates else evenTemplates).size) (x : String)
    (h : nativeSpell? odd l = some x) : Pre "c43-r1-BF0:" x := by
  have htpl : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some ((if odd then oddTemplates else evenTemplates)[l.1]'hlt) :=
    Array.getElem?_eq_getElem hlt
  generalize (if odd then oddTemplates else evenTemplates)[l.1]'hlt = t at htpl
  obtain ⟨arity, keyMode, template⟩ := t
  have ht := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced.1 odd l.1
      (arity, keyMode, template) htpl
  simp only [nativeSpell?, htpl] at h
  generalize (if keyMode then keyNames else stationNames) = names at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst x
    exact ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at hx
    subst x
    exact cbp_fill_pre template arg "{0}" (Or.inl rfl) ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    subst x
    exact cbp_fill_pre _ arg' "{1}" (Or.inr rfl) (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
  · contradiction

theorem sideSpell_bf (d : Fin 4) (t : String) :
    ∃ r, sideSpell d ("c43-r1-BF0:" ++ t) = "c43-r1-B" ++ r := by
  unfold sideSpell
  have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
    simp only [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
      "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  exact replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
    ("FUP" ++ toString d.val) (by decide) (by decide)

theorem sideSpell_invalid (d : Fin 4) (n : Nat) :
    ∃ r, sideSpell d ("~CBP-invalid:" ++ toString n) = "~CBP-invalid:" ++ r := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  exact replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val) (by decide) (by decide)

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Passes.Out.BtermLiftRegistration
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL allShapes)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile strTile_eq)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace RouteFace_shallow)

theorem initialLabel_launch (side : Fin 4) (odd : Bool) :
    initialLabel (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm := by
  cases odd <;> rfl

theorem route_label_ne_initial
    (p q : Parity) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q key l ≠ initialLabel p := by
  intro h
  have hn := Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 (.lo p initial 3)
  have hb := Tile.Construction.Passes.Lift.Lft1LabelDir.north_endsBr (.lo p initial 3)
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.route_class q key l hl with
    hlast | ⟨hr, _⟩ | ⟨x, i, hx, _⟩
  · rw [h] at hlast
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr hb hlast
  · have hc := Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q key
    rw [← hr, h] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hn hc) (by decide)
  · have hc := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 x i
    rw [← hx, h] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hn hc) (by decide)

theorem not_recvCopy_initial (p : Parity) (d : Direction 3) :
    ¬ RecvCopy (initialLabel p) d := by
  rintro (⟨q, j, mu, b, gamma, hg, hs, _⟩ |
    ⟨q, j, mu, l, hl, hs, _⟩)
  · exact copy_station_label_ne_initial p q j mu b gamma hg hs
  · exact copy_route_label_ne_initial p q j mu l hl hs

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

theorem route_bare_north_face
    (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s)
    (frame : Fin 4)
    (hn : HeadIn HNorth (Tile.Construction.Frames.Frozen.label frame s)) :
    e = zp := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨parity, key, port, hport, hspell⟩ := h
  by_cases hp : port = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst port
    exact hport
  · have hs : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++
          Tile.Construction.Family.SelectKeyedRoute.stem parity port ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hspell]
      cases port with
      | launch => exact absurd rfl hp
      | _ =>
        unfold Tile.Construction.Family.SelectKeyedRoute.spell
        simp [String.append_assoc, htoString]
    rw [hs, Tile.Construction.Frames.Frozen.label, String.append_assoc] at hn
    exact False.elim (not_headIn_of_sep (by decide) hn)

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU initialLabel_launch)

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit NativeFrame EntryRef plainTile Engine)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit plainTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Out.BtermLiftRegistration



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

theorem station_input (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : en.t en.ind = some (inLab en) :=
  Tile.Construction.Passes.Lift.Lift1J.inFace_some ((Tile.Construction.Passes.Lift.Lift1J.allShapes
      p b b).ent en hen).1

theorem station_face (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : StationFace p b (tag p identityState b (inLab en)) :=
  ⟨en, hen, en.ind, by simp only [relabel, station_input p b en hen, Option.map_some]⟩

theorem station_recv (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.Lift1J.recvTile (tag p identityState b (inLab en)) =
      some (relabel (tag p identityState b) en.t) ∧
      Tile.Construction.Passes.Lift.Lift1J.dirG (tag p identityState b (inLab en)) = en.ind := by
  apply Tile.Construction.Passes.Lift.Lift1J.recv_in p identityState b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

/-- Full coloured source-tile recovery between two actual COPY stations,
with independent frames. Equality of input spellings retains both colours. -/
theorem copy_station
    (p p' : Parity) (j j' : Pass) (mu mu' b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b b) (hen' : en' ∈ ents p' b' b')
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' (copyStationTile p' j' mu' b' en')
        (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG2 j mu
          (tag p identityState b (inLab en))))) :
    f' = f ∧ j = j' ∧ mu = mu' ∧
      Tile.Construction.Frames.Frozen.tile f' (copyStationTile p' j' mu' b' en') =
        Tile.Construction.Frames.Frozen.tile f (copyStationTile p j mu b en) := by
  have query : RecvLft (spellG2 j mu (tag p identityState b (inLab en))) en.ind :=
    Or.inr (Or.inl ⟨p, j, mu, b, _, station_face p b en hen, rfl,
      (station_recv p b en hen).2⟩)
  have oriented : OrientedBy RecvLft (copyStationTile p' j' mu' b' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (Tile.Construction.Passes.Lift.LftCopyGrammar.station_oriented p'
        j' mu' b' en' hen')
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : spellG2 j mu (tag p identityState b (inLab en)) =
      spellG2 j' mu' (tag p' identityState b' (inLab en')) := by
    apply Option.some.inj
    simpa only [copyStationTile, relabel, station_input p' b' en' hen',
      Option.map_some] using incoming.symm
  obtain ⟨sameJ, sameM, sameG⟩ := Colour.station_inj
    (station_face p b en hen) (station_face p' b' en' hen') labelEq
  have tiles := congrArg Tile.Construction.Passes.Lift.Lift1J.recvTile sameG
  rw [(station_recv p b en hen).1, (station_recv p' b' en' hen').1] at tiles
  have native := Option.some.inj tiles
  refine ⟨sameF, sameJ, sameM, ?_⟩
  subst f'
  subst j'
  subst mu'
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  exact congrArg (relabel (spellG2 j mu)) native.symm

theorem actual_sub_all : ∀ en ∈ SourceMembership.actualE, en ∈
    Tile.Construction.Passes.Lift.Lift1RouteJ.allE := by
  intro en member
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq]
  exact List.mem_append_left _ member

theorem actual_no_launch (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        en ≠ .launch := by
  have nd := Tile.Construction.Passes.Lift.Lift1RouteJ.nodup_all
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq, List.map_append, List.map_singleton] at nd
  intro same
  have separate := (List.nodup_append.mp nd).2.2
  exact separate _ (List.mem_map_of_mem hen) _ (List.mem_singleton_self _)
    (by change Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = .launch; exact same)

theorem route_face (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  ⟨en, hen, en.ind, Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1⟩

/-- Original unpainted station recovery retains every original LIFT1 state
and transition context, while quotienting only labels normalized by tag. -/
theorem lift_station
    (p p' : Parity) (s s' : Tile.Construction.Passes.Lift.Lft1Control.State) (b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (hen' : en' ∈ ents p' b' (Tile.Construction.Passes.Lift.Lft1Control.written s' b'))
    (f f' : Fin 4)
    (face :
        Tile.Construction.Frames.Frozen.tile f'
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p' s' b' en')
      (rot f en.ind) = some (Tile.Construction.Frames.Frozen.label f
          (spellG (tag p s b (inLab en))))) :
    f' = f ∧
        Tile.Construction.Frames.Frozen.tile f'
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p' s' b' en') =
      Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en) := by
  have input : en.t en.ind = some (inLab en) :=
    Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
  have input' : en'.t en'.ind = some (inLab en') :=
    Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p' b' _).ent en' hen').1
  have c := Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen en.ind
      (tag p s b (inLab en))
    (by simp only [relabel, input, Option.map_some])
  have c' := Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p' s' b' en' hen' en'.ind
      (tag p' s' b' (inLab en'))
    (by simp only [relabel, input', Option.map_some])
  have queryRecv := Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen
  have candidateRecv := Tile.Construction.Passes.Lift.Lift1J.recv_in p' s' b'
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p' b' _) en' hen'
  have query : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL (spellG (tag p s b (inLab en)))
      en.ind :=
    Or.inl ⟨_, c, rfl, queryRecv.2⟩
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_fun
        Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe
    (Tile.Construction.Passes.Lift.Lft1ComponentOrient.station_oriented p' s' b' en' hen') _ en.ind
        query f f' face
  have labels : spellG (tag p s b (inLab en)) = spellG (tag p' s' b' (inLab en')) := by
    apply Option.some.inj
    simpa only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq, relabel, input',
        Option.map_some] using incoming.symm
  have sameG := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
    Tile.Construction.Family.FStationCodebook.liftFinal _ _ c c' labels
  have tiles := congrArg Tile.Construction.Passes.Lift.Lift1J.recvTile sameG
  rw [queryRecv.1, candidateRecv.1] at tiles
  refine ⟨sameF, ?_⟩
  subst f'
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,
      Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq]
  exact congrArg (relabel spellG) (Option.some.inj tiles).symm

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

theorem app {s t : String} (hs : NoTilde s) (ht : NoTilde t) : NoTilde (s ++ t) := by
  simpa only [NoTilde, String.toList_append, List.mem_append, not_or] using And.intro hs ht

theorem nat_field (n : Nat) : NoTilde (toString n) := by
  intro member
  exact (Tile.Construction.Passes.Lift.LftCopyGrammar.noHot_nat n '~' member).2.2 rfl

theorem par_field (p : Parity) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p) := by
  cases p <;> decide

theorem key_field (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by cases k <;> decide

/-- A literal leaf: the tilde is not among its characters (`simp` reads the characters of the
literal; a non-literal field has no character list to read and the leaf fails). -/
theorem lit_field {s : String} (h : '~' ∉ s.toList) : NoTilde s := h

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

theorem conditional {c : Prop} [Decidable c] {s t : String}
    (hs : NoTilde s) (ht : NoTilde t) : NoTilde (if c then s else t) := by split <;> assumption

theorem shear_field (s : String) (n : Nat) (hs : NoTilde s) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  ((
      focus
          ((repeat' (first
            | assumption
            | with_reducible_and_instances
                apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
            | with_reducible
                apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
            | with_reducible
                exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
            | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                (by simp))); done)))

theorem old_route_base (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) (notLaunch : l ≠ .launch) :
        NoTilde (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
      Tile.Construction.Passes.Lift.Lft1Route.tailFork,
          Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
          Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westIn,
          Tile.Construction.Passes.Lift.Lft1Route.westEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westArrive,
      Tile.Construction.Passes.Lift.Lft1Route.upperStart,
          Tile.Construction.Passes.Lift.Lft1Route.headEdge,
      Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        focus
            ((repeat' (first
              | assumption
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.app
              | with_reducible
                  apply @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.conditional
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.nat_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.par_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.bit_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.edge_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.state_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.tagged_field _ _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.key_field _
              | with_reducible
                  exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.transition_field _
              | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.lit_field
                  (by simp))); done)))

theorem old_route_no_tilde (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    NoTilde (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear_field _ n (ih noLaunch)
  case launch => exact noLaunch.elim
  case missing =>
    change NoTilde "<missing-crossing>"
    decide
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply old_route_base
    intro eq
    cases eq

theorem copy_has_tilde (j : Pass) (mu : Mode) (s : String) :
    '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s).toList := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by simp))

theorem shear_has_tilde (s : String) (n : Nat) (hs : '~' ∈ s.toList) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hs)))

theorem copy_station_has_tilde (j : Pass) (mu : Mode) (g : GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true) : '~' ∈
        (spellG2 j mu g).toList := by
  cases g with
  | rdr p s l => exact copy_has_tilde j mu _
  | prv p s b l =>
    cases l <;> try (simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
                        Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at hg)
    case shear a n =>
      cases a <;> try (simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
                          Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at hg)
      all_goals exact shear_has_tilde _ n (copy_has_tilde j mu _)
    all_goals exact copy_has_tilde j mu _

theorem copy_route_has_tilde (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  induction l
  case launch => exact noLaunch.elim
  case missing => exact shallow.elim
  case shear a n ih =>
    have sa : Tile.Construction.Passes.Lift.SpellFaithful.Shallow a := by
      cases a <;> simp_all [Tile.Construction.Passes.Lift.SpellFaithful.Shallow,
          Tile.Construction.Passes.Lift.SpellFaithful.NotShear]
    exact shear_has_tilde _ n (ih sa noLaunch)
  all_goals
    change '~' ∈ (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu _).toList
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)]
    exact copy_has_tilde _ _ _

/-- Original emitted LIFT1 route-input spellings cannot be painted COPY
station inputs. The actual route launch is deliberately not covered here. -/
theorem old_route_copy_station_ne (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    (j : Pass) (mu : Mode) (g : GLab) (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g =
        true) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l ≠ spellG2 j mu g := by
  intro eq
  exact old_route_no_tilde p k l noLaunch (eq ▸ copy_station_has_tilde j mu g hg)

theorem old_route_copy_route_ne
    (p q : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l m : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (noL : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    (sm : Tile.Construction.Passes.Lift.SpellFaithful.Shallow m)
        (noM : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch m)
    (j : Pass) (mu : Mode) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l ≠
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase q j mu) m := by
  intro eq
  exact old_route_no_tilde p k l noL (eq ▸ copy_route_has_tilde q j mu m sm noM)

theorem tag_eq_reset {p q : Parity} {s t : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool} {l : LL} (h : tag p s b l = GLab.rdr q t .reset) : l = .reset := by
  cases l <;> simp_all [tag, Tile.Construction.Passes.Lift.Lift1J.tag']

theorem query_canonical (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p s b (inLab en)) = true := by
  have input := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen en.ind _
    (by simp only [relabel, input, Option.map_some])

theorem input_not_reset_head (p : Parity) (s :
    Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    ¬ Tile.Construction.Travel.TrvLabelDir.Char7 'r' (spellG (tag p s b (inLab en))) := by
  intro resetHead
  have canonical := query_canonical p s b en hen
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _ canonical with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq] at resetHead
    exact (by decide : ('n' : Char) ≠ 'r')
      (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port) resetHead)
  · rw [eq] at resetHead
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 q t port with hg | he
    · exact (by decide : ('g' : Char) ≠ 'r') (Tile.Construction.Travel.TrvLabelDir.char7_eq hg
        resetHead)
    · exact (by decide : ('e' : Char) ≠ 'r') (Tile.Construction.Travel.TrvLabelDir.char7_eq he
        resetHead)
  · have same := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
      Tile.Construction.Family.FStationCodebook.liftFinal _ (GLab.rdr q t .reset) canonical rfl eq
    have localReset := tag_eq_reset same
    have inputOK := ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp [Tile.Construction.Passes.Lift.Lift1J.inOK, localReset,
        Tile.Construction.Passes.Lift.Lift1J.isPriv] at inputOK
  · rw [eq] at resetHead
    exact (by decide : ('s' : Char) ≠ 'r')
      (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ n) resetHead)

/-- Every actual station input is distinct from every shallow original
keyed-route label. Productive/dormant reset aliases are rejected by inOK,
not by assuming source activity or equality of predecessor states. -/
theorem station_route_ne
    (p q : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    spellG (tag p s b (inLab en)) ≠ Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q k l := by
  intro eq
  have canonical := query_canonical p s b en hen
  have ending := Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr _ canonical
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.route_class q k l shallow with
    notBr | ⟨reset,_⟩ | ⟨x,n,shear,inner⟩
  · rw [← eq] at notBr
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr ending notBr
  · have head := Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q k
    rw [← reset, ← eq] at head
    exact input_not_reset_head p s b en hen head
  · have routeS := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 x n
    rw [← shear, ← eq] at routeS
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _ canonical with
      ⟨port,shape⟩ | ⟨p',s',port,shape⟩ | ⟨_,p',s',shape⟩ | ⟨port,m,shape⟩
    · rw [shape] at routeS
      exact (by decide : ('n' : Char) ≠ 's')
        (Tile.Construction.Travel.TrvLabelDir.char7_eq
            (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port) routeS)
    · rw [shape] at routeS
      rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p' s' port with hg | he
      · exact (by decide : ('g' : Char) ≠ 's') (Tile.Construction.Travel.TrvLabelDir.char7_eq hg
          routeS)
      · exact (by decide : ('e' : Char) ≠ 's') (Tile.Construction.Travel.TrvLabelDir.char7_eq he
          routeS)
    · rw [shape] at routeS
      exact (by decide : ('r' : Char) ≠ 's')
        (Tile.Construction.Travel.TrvLabelDir.char7_eq
            (Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p' s') routeS)
    · have sameInner := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_split
        (shape.symm.trans (eq.trans shear))
      rcases inner with notBr | reset
      · rw [← sameInner] at notBr
        exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr
            (Tile.Construction.Passes.Lift.Lft1LabelDir.north_endsBr port) notBr
      · have north := Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port
        rw [sameInner, reset] at north
        exact (by decide : ('n' : Char) ≠ 'r')
          (Tile.Construction.Travel.TrvLabelDir.char7_eq north
              (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q k))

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

theorem char_mem_paintWord {c : Char} {a : Atom} {w : List Atom}
    (ha : a ∈ w) (hc : c ∈ (atomSpell a).toList) :
    c ∈ (paintWord w).toList := by
  revert ha
  induction w with
  | nil => intro ha; cases ha
  | cons b w ih =>
    intro ha
    change c ∈ (atomSpell b ++ paintWord w).toList
    rw [String.toList_append, List.mem_append]
    rcases List.mem_cons.mp ha with hab | haw
    · subst b
      exact Or.inl hc
    · exact Or.inr (ih haw)

theorem copyAtoms_marks (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (w : List Piece) (hslot : Piece.state ∈ w ∨ Piece.key ∈ w) :
    'L' ∈ (paintWord (copyAtoms j mu w)).toList := by
  rcases hslot with hs | hk
  · apply char_mem_paintWord (a := Atom.state j)
    · change Atom.state j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hs))
    · simp [atomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName, String.toList_append]
  · apply char_mem_paintWord (a := Atom.key j)
    · change Atom.key j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hk))
    · simp [atomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey, String.toList_append]

theorem baseWord_slot (p : Tile.Construction.Passes.Delay.Control.Parity) (b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hl :
        Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true)
    (hs : ∀ a n, l ≠ .shear a n) :
    Piece.state ∈ baseWord p b l ∨ Piece.key ∈ baseWord p b l := by
  cases l with
  | shear a n => exact (hs a n rfl).elim
  | missing => simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL] at hl
  | guide g => cases g <;> simp [baseWord]
  | _ => simp [baseWord, stateWord, transitionWord]

theorem stationWord_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true →
      'L' ∈ (paintWord (stationWord p j mu b l)).toList := by
  induction l with
  | shear l n ih =>
    intro hl
    have hi : Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true := by
      cases l <;>
        simp_all [Tile.Construction.Passes.Delay.SpellFaithful2.okL,
            Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    simpa only [stationWord, paint_shearWord] using
        Tile.Construction.Family.FReceivingCompat.lft_shear_hasL _ n (ih hi)
  | missing =>
    simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL]
  | _ =>
    intro hl
    apply copyAtoms_marks
    apply baseWord_slot _ _ _ hl
    intro a n he
    cases he

theorem StationFace_marks {p : Tile.Construction.Passes.Delay.Control.Parity} {b : Bool}
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {gamma : Tile.Construction.Passes.Lift.Lift1J.GLab} (h : StationFace p b gamma) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma).toList := by
  obtain ⟨en, hen, e, he⟩ := h
  change (en.t e).map (Tile.Construction.Passes.Lift.Lift1J.tag p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b) =
    some gamma at he
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b b) en
      hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag, ← paint_stationWord]
  exact stationWord_marks p j mu b l h2

theorem routeBaseWord_slot (p : Tile.Construction.Passes.Delay.Control.Parity)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l)
    (hne : l ≠ .launch) :
    Piece.state ∈ routeBaseWord p l ∨ Piece.key ∈ routeBaseWord p l := by
  cases l with
  | launch => exact (hne rfl).elim
  | shear a n => exact hl.elim
  | missing => exact hl.elim
  | _ => simp [routeBaseWord, keyedWord]

theorem routeWord_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l → NoLaunch l →
      'L' ∈ (paintWord (routeWord p j mu l)).toList := by
  induction l with
  | launch =>
    intro _ hn
    exact hn.elim
  | missing =>
    intro hs _
    exact hs.elim
  | shear l n ih =>
    intro hs hn
    have hs' : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l :=
      Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear hs
    simpa only [routeWord, paint_shearWord] using
        Tile.Construction.Family.FReceivingCompat.lft_shear_hasL _ n (ih hs' hn)
  | _ =>
    intro _ _
    apply copyAtoms_marks
    apply routeBaseWord_slot
    · trivial
    · intro he
      cases he

theorem RouteFace_nonlaunch_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) (hl : RouteFace l) (hne : l ≠ .launch) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  rw [← paint_routeWord]
  apply routeWord_marks p j mu l (RouteFace_shallow hl)
  exact noLaunch_of_shallow l (RouteFace_shallow hl) hne
    (fun n he => RouteDomain.RouteFace_not_shear_launch n (he ▸ hl))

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

/-- Transport abstract character membership before substituting any source
state/token serializer. All four String arguments remain independent. -/
theorem context_mem (c : Char) (pre mid post tail : String) (hm : c ∈ mid.toList) :
    c ∈ (pre ++ mid ++ post ++ tail).toList := by
  rw [String.toList_append,String.toList_append,String.toList_append]
  exact List.mem_append_left tail.toList (List.mem_append_left post.toList
    (List.mem_append_right pre.toList hm))

theorem reset_mem (c : Char) (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (hm : c ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList) :
    c ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token).toList := by
  exact context_mem c
      ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ ",")
    (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) "]~"
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) hm

theorem stateY (s : Tile.Construction.Passes.Delay.Control.DState) :
    'Y' ∈ (Tile.Construction.Passes.Delay.Control.stateName s).toList := by
  rcases s with ⟨s,hs⟩
  cases s <;> simp [Tile.Construction.Passes.Delay.Control.stateName,String.toList_append]

theorem sourceY (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) :
    'Y' ∈ (Tile.Construction.Passes.Delay.Control.sourceStateName p s).toList := by
  simp [Tile.Construction.Passes.Delay.Control.sourceStateName,String.toList_append,stateY]

theorem transitionY (tr : Tile.Construction.Passes.Delay.Core.Transition) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr).toList := by
  simp [Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,String.toList_append,sourceY]

theorem keyY (k : Tile.Construction.Passes.Delay.Control.DKey) :
    'Y' ∈ (Tile.Construction.Passes.Delay.WestSpelling.keySpell k).toList := by
  cases k <;> simp [Tile.Construction.Passes.Delay.WestSpelling.keySpell,String.toList_append]

theorem northY (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.spell mu port).toList := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp [String.toList_append,sourceY,transitionY]

theorem guideY (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState)
        (port : Tile.Construction.Passes.Delay.Core.GuidePort) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s port).toList := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
  all_goals simp [String.toList_append,stateY]

theorem resetMY (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    'M' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList ∨
      'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList := by
  cases token with
  | live k => exact Or.inr (keyY k)
  | dormant s =>
    cases state : s.val with
    | idle phase =>
      simp [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
          Tile.Construction.Passes.Delay.StateView.view,
        state,String.toList_append]
    | output phase first held seen =>
      cases seen <;> cases held <;>
        simp [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
            Tile.Construction.Passes.Delay.StateView.view,
          state,String.toList_append]

/-- Every implemented non-gate original DELAY label carries its source
DLY field or the literal dormant fallback's M. No false all-label noM
or productive-reset restriction is used. -/
theorem implementedMY (g : Tile.Construction.Passes.Delay.Core.Label)
    (implemented : Tile.Construction.Passes.Delay.FaceSupport.Implemented g)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    'M' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList ∨
      'Y' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact Or.inr (northY mu port)
  | guide mu p s port => exact Or.inr (guideY mu p s port)
  | excursion mu p k port => exact implemented.elim
  | resetStart mu p token =>
    exact (resetMY token).elim
      (fun hm => Or.inl (reset_mem 'M' mu p token hm))
      (fun hy => Or.inr (reset_mem 'Y' mu p token hy))

  | west g =>
    right
    simp [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
      String.toList_append,keyY]
  | route mu p k port =>
    right
    simp [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
      String.toList_append,keyY]
  | gate mu p => exact (notGate mu p rfl).elim

theorem frame_noMY (f : Fin 4) :
    'M' ∉ (Tile.Construction.Frames.Frozen.suffix f).toList ∧ 'Y' ∉
        (Tile.Construction.Frames.Frozen.suffix f).toList := by
  have digits (c : Char) (hc : c.isDigit ≠ true) : c ∉ (toString f.val).toList := by
    intro member
    exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val c
        (by simpa using member))
  unfold Tile.Construction.Frames.Frozen.suffix
  split
  · exact ⟨by decide,by decide⟩
  · constructor
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'M' ∉ ("@F" : String).toList) (digits 'M' (by decide))
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'Y' ∉ ("@F" : String).toList) (digits 'Y' (by decide))

theorem frame_noL (f : Fin 4) : 'L' ∉ (Tile.Construction.Frames.Frozen.suffix
    f).toList := by
  have digits : 'L' ∉ (toString f.val).toList := by
    intro member
    have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val 'L'
        (by simpa using member)
    contradiction
  unfold Tile.Construction.Frames.Frozen.suffix
  split
  · decide
  · simpa only [String.toList_append,List.mem_append,not_or] using
      And.intro (by decide : 'L' ∉ ("@F" : String).toList) digits

theorem render_eq (s : String) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (s,j) =
        Tile.Construction.Frames.Frozen.label j s := by
  simp only [Tile.Construction.Family.F0DelayTagged.render,Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix]
  split <;> simp only [String.append_empty,String.append_assoc]

theorem boundary_eq (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  cases g <;> (try exact (notGate _ _ rfl).elim)
  all_goals
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j) = _
    rw [zero_add,render_eq]
    rfl

theorem gate_noL (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Fin 4) : 'L' ∉ (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.gate mu p) j).toList := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,render_eq]
  have base : 'L' ∉ (Tile.Construction.Family.F0DelayTagged.gateBase mu p).toList := by
    rw [← Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu p]
    exact Tile.Construction.Family.FReceivingCompat.trv_north_noL _
  simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append,not_or]
  exact ⟨base,frame_noL _⟩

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

theorem SourceInput.input (a : SourceInput) : a.tile a.dir = some a.label := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp only [tile,dir,label,Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,relabel,
        hin,Option.map_some]
  | liftRoute p k en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en
          (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,relabel,hin,
        Option.map_some]
  | copyStation p j mu b en hen =>
    simp only [tile,dir,label,copyStationTile,relabel,
      NativeReflection.station_input p b en hen,Option.map_some]
  | copyRoute p j mu en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en
          (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,copyRouteTile,relabel,hin,Option.map_some]

theorem SourceInput.receiving (a : SourceInput) : RecvLft a.label a.dir := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    refine Or.inl (Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,?_⟩,rfl,?_⟩)
    · simp only [relabel,hin,Option.map_some]
    · exact (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
        (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen).2
  | liftRoute p k en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inl (Or.inr ⟨p,k,_,NativeReflection.route_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en all).2⟩)
  | copyStation p j mu b en hen =>
    exact Or.inr (Or.inl ⟨p,j,mu,b,_,NativeReflection.station_face p b en hen,rfl,
      (NativeReflection.station_recv p b en hen).2⟩)
  | copyRoute p j mu en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inr (Or.inr ⟨p,j,mu,_,NativeReflection.route_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en all).2⟩)

theorem SourceInput.member (a : SourceInput) :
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
    exact Finset.mem_union_right _ (SourceMembership.lift_route_mem p k en hen)
  | copyStation p j mu b en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (SourceMembership.station_mem p j mu b en hen)
  | copyRoute p j mu en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (SourceMembership.route_mem p j mu en hen)

theorem SourceInput.of_member (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ∃ a : SourceInput, t =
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
    · obtain ⟨p,k,en,hen,he⟩ := SourceMembership.lift_route_cases t hr
      exact ⟨.liftRoute p k en hen,he⟩
  · rcases SourceMembership.copy_cases t hc with ⟨p,j,mu,b,en,hen,he⟩ | ⟨p,j,mu,en,hen,he⟩
    · exact ⟨.copyStation p j mu b en hen,he⟩
    · exact ⟨.copyRoute p j mu en hen,he⟩

theorem SourceInput.oriented (a : SourceInput) :
    OrientedBy RecvLft a.tile a.dir := by
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented a.tile
      a.member
  by_cases same : a.dir = i
  · simpa only [same] using oriented
  · have outgoing := oriented.2 a.dir a.label a.input same
    have absurd := recvLft_functional a.label a.dir a.dir.opposite a.receiving outgoing
    exact (Direction.opposite_ne_self a.dir absurd.symm).elim

theorem actual_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : Tile.Construction.Passes.Lift.SpellFaithful.Shallow
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow
    (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))

theorem actual_noLaunch (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) := by
  have face := NativeReflection.route_face en (NativeReflection.actual_sub_all en hen)
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow _
      (actual_shallow en hen)
    (NativeReflection.actual_no_launch en hen)
    (fun n eq => Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch
        n (eq ▸ face))

theorem copy_canonical (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p identityState b (inLab en)) =
        true := by
  apply SourceSeparation.query_canonical p identityState b en
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

theorem SourceInput.recover (q c : SourceInput) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' c.tile (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    f' = f ∧ Tile.Construction.Frames.Frozen.tile f' c.tile =
        Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨sameFrame,_,incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe c.oriented q.label q.dir q.receiving f f' face
  have labels : q.label = c.label := Option.some.inj (incoming.symm.trans c.input)
  cases q with
  | liftStation p s b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact NativeReflection.lift_station p pc s sc b bc en ec hen hc f f' face
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.station_route_ne p pc s b en hen kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_shallow ec hc) labels).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag p s b (inLab en))
          (SourceSeparation.query_canonical p s b en hen) jc mc (tag pc identityState bc (inLab ec))
          (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag p s b (inLab en))
          (SourceSeparation.query_canonical p s b en hen) pc jc mc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_shallow ec hc)
          (actual_noLaunch ec hc) labels).elim
  | liftRoute p k en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.station_route_ne pc p sc bc ec hc k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_shallow en hen)
          labels.symm).elim
    | liftRoute pc kc ec hc =>
      have h := NativeReflection.lift_route p pc k kc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne p k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_noLaunch en hen) jc mc
          (tag pc identityState bc (inLab ec)) (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne p pc k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_noLaunch en hen)
          (actual_shallow ec hc) (actual_noLaunch ec hc) jc mc labels).elim
  | copyStation p j mu b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag pc sc bc (inLab ec))
          (SourceSeparation.query_canonical pc sc bc ec hc) j mu (tag p identityState b (inLab en))
          (copy_canonical p b en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne pc kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_noLaunch ec hc) j mu
          (tag p identityState b (inLab en)) (copy_canonical p b en hen) labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      have h := NativeReflection.copy_station p pc j jc mu mc b bc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.copy_station_route_ne p pc j jc mu mc b en hen ec hc labels).elim
  | copyRoute p j mu en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag pc sc bc (inLab ec))
          (SourceSeparation.query_canonical pc sc bc ec hc) p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_shallow en hen)
          (actual_noLaunch en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne pc p kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec)
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_noLaunch ec hc)
          (actual_shallow en hen) (actual_noLaunch en hen) j mu labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.copy_station_route_ne pc p jc j mc mu bc ec hc en hen
          labels.symm).elim
    | copyRoute pc jc mc ec hc =>
      have h := NativeReflection.copy_route p pc j jc mu mc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2.2⟩

theorem native_fibre (q : SourceInput) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    f' = f ∧ Tile.Construction.Frames.Frozen.tile f' t =
        Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨c,rfl⟩ := SourceInput.of_member t ht
  exact SourceInput.recover q c f f' face

/-- The actual designated inputs carry their original LIFT state/key field.
The genuine produced reset and terminal launch aliases are not asserted to
have this property on all faces. -/
theorem SourceInput.hasL (q : SourceInput) : 'L' ∈ q.label.toList := by
  cases q with
  | liftStation p s b en hen =>
    rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker _
      (SourceSeparation.query_canonical p s b en hen) with marker | ⟨_,q,t,reset⟩
    · exact marker
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q t
      rw [← reset] at hr
      exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  | liftRoute p k en hen =>
    exact Tile.Construction.Family.FReceivingCompat.lft_route_hasL p k _ (actual_shallow en hen)
  | copyStation p j mu b en hen =>
    exact SourceMarks.StationFace_marks j mu (NativeReflection.station_face p b en hen)
  | copyRoute p j mu en hen =>
    exact SourceMarks.RouteFace_nonlaunch_marks p j mu _
      (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))
      (NativeReflection.actual_no_launch en hen)

theorem SourceInput.noMY (q : SourceInput) :
    'M' ∉ q.label.toList ∧ 'Y' ∉ q.label.toList := by
  constructor
  · exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'M' (Or.inl rfl) q.receiving
  · exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y' (Or.inr rfl) q.receiving

theorem SourceInput.not_tdm (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm q.label d) : False := by
  rcases h with ⟨j,mu,g,hg,eq,_⟩ | ⟨j,mu,p,en,hen,eq,_⟩
  · exact q.noMY.1 (eq ▸ Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M j mu g hg)
  · rcases Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit j mu p _
      (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen) with hm | hy
    · exact q.noMY.1 (eq ▸ hm)
    · exact q.noMY.2 (eq ▸ hy)

/-- The four genuine TRAVEL→TDM/DELAY launches are kept in the alternative,
not incorrectly classified as labels omitting L. -/
theorem trv_noL_or_tdm {L : String} {d : Direction 3}
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir L d) :
    'L' ∉ L.toList ∨ ∃ e, Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L e := by
  rcases h with ⟨g,hg,rfl,_⟩ | ⟨p,k,port,rfl,_⟩ | ⟨p,k,rfl,_⟩
  · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_station_noL g hg)
  · by_cases launch : port = .launch
    · subst port
      change 'L' ∉ (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList ∨ _
      cases k with
      | contD | nextD =>
        exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_north_noL
          (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))
      | contT | nextT =>
        exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_north_noL
          (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))
      | delayD => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch
          p.flip .D⟩
      | delayT => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch
          p.flip .T⟩
      | tdmD => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch p.flip .D⟩
      | tdmT => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch p.flip .T⟩
      | tdn0 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 1)
      | tdn1 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 4)
      | tdn3 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 10)
    · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_port_noL p k port launch)
  · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_routeReset_noL p k)

theorem SourceInput.not_trv (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir q.label d) : False := by
  rcases trv_noL_or_tdm h with noL | ⟨e,hm⟩
  · exact noL q.hasL
  · exact q.not_tdm e hm

theorem SourceInput.not_tdn (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn q.label d) : False :=
  (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids h).1 q.hasL

/-- Recover the native label of the *actual physical face*. No output face
is silently replaced by a designated input or by an existential direction. -/
theorem SourceInput.label_from_face (q : SourceInput)
    {R : String → Direction 3 → Prop} (safe : Tile.Construction.Family.FOrientCore.Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3} (oriented : OrientedBy R t i)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    ∃ d, R q.label d := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨_,same⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs safe oriented _ a ha)
    (recvLft_safe _ _ q.receiving) labels
  by_cases atInput : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f'.val)).symm (rot f q.dir) = i
  · rw [atInput,same] at ha
    exact ⟨i,oriented.1 q.label ha⟩
  · rw [same] at ha
    exact ⟨_,oriented.2 _ q.label ha atInput⟩

theorem SourceInput.trv_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
        (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Travel.TrvComponentOrient.trv_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Family.FOrientCore.trv_safe
    (Tile.Construction.Family.FOrientCore.of_trv oriented) f f' face
  exact q.not_trv d hd

theorem SourceInput.tdn_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
        (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      oriented f f' face
  exact q.not_tdn d hd

theorem SourceInput.tdm_ne (q : SourceInput)
    (t : PhysicalTile 3 String)
        (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      oriented f f' face
  exact q.not_tdm d hd

theorem SourceInput.framed_noMY (q : SourceInput) (f : Fin 4) :
    'M' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList ∧
      'Y' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList := by
  simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨q.noMY.1,(DlyMarks.frame_noMY f).1⟩,
    ⟨q.noMY.2,(DlyMarks.frame_noMY f).2⟩⟩

theorem SourceInput.dly_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
        (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (f : Fin 4) : t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro face
  obtain ⟨g,hg,equal⟩ := Option.map_eq_some_iff.mp face
  have implemented := Tile.Construction.Passes.Delay.FaceSupport.source_implemented u hu _ g hg
  by_cases gate : ∃ mu p, g = .gate mu p
  · obtain ⟨mu,p,rfl⟩ := gate
    have noL := DlyMarks.gate_noL mu p j
    apply noL
    rw [equal,Tile.Construction.Frames.Frozen.label,String.toList_append]
    exact List.mem_append_left _ q.hasL
  · have notGate : ∀ mu p, g ≠ .gate mu p := by
      intro mu p same
      exact gate ⟨mu,p,same⟩
    have raw := DlyMarks.implementedMY g implemented notGate
    rw [DlyMarks.boundary_eq g j notGate] at equal
    have hit : 'M' ∈ (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Delay.Spelling.spell g)).toList ∨
        'Y' ∈
            (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
            g)).toList := by
      simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append]
      tauto
    rw [equal] at hit
    exact hit.elim (q.framed_noMY f).1 (q.framed_noMY f).2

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

/-- Complete actual F-family receiver projection. All five installed source
components are consumed. Actual DELAY gates keep their intrinsic frame tag;
actual TDM/DELAY and terminal COPY/TRV launch outputs are not deleted. -/
theorem f_input_fibre (q : SourceInput) (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock) (f : Fin 4)
    (face : t (rot f q.dir) = some (Tile.Construction.Frames.Frozen.label f q.label)) :
    t = Tile.Construction.Frames.Frozen.tile f q.tile := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.trv_ne u hu f j face).elim
  · exact (q.dly_ne j t ht f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (native_fibre q u hu f j face).2
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdm_ne u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdn_ne u hu f j face).elim

/-- The framed input equation of an actual source entry. -/
theorem SourceInput.framed_input (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot,Equiv.symm_apply_apply,q.input,Option.map_some]

/-- The framed original query tile lies in the old stock, through the literal
`Fam.f` component injection and the lft arm of `F_stock`. -/
theorem SourceInput.oldStock_framed (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f,?_⟩
  change Tile.Construction.Frames.Frozen.tile f q.tile ∈
      (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  change Tile.Construction.Frames.Frozen.tile f q.tile ∈
    (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
        (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) f).lift
          Tile.Construction.Family.F0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ q.member

/-- A non-gate boundary label carries the DELAY `M`/`Y` marker, contradicting the
actual LIFT1/COPY label's marker freeness. -/
theorem SourceInput.boundary_ne (q : SourceInput) (j f : Fin 4)
    (g : Tile.Construction.Passes.Delay.Core.Label) (notGate : ∀ mu p, g ≠ .gate mu p)
    (implemented : Tile.Construction.Passes.Delay.FaceSupport.Implemented g)
    (h : Tile.Construction.Frames.Frozen.label f q.label =
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) :
    False := by
  have raw := DlyMarks.implementedMY g implemented notGate
  have eq := DlyMarks.boundary_eq g j notGate
  have key := h.trans eq
  rcases raw with hm | hy
  · have hmem : 'M' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ hm
    rw [← key] at hmem
    exact (q.framed_noMY f).1 hmem
  · have hmem : 'Y' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ hy
    rw [← key] at hmem
    exact (q.framed_noMY f).2 hmem

/-- Fresh replacement tiles never carry an actual LIFT1/COPY receiving label. -/
theorem SourceInput.new_ne (q : SourceInput)
    (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j f : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
        (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i e ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨ph, bit, first, final, hk⟩ :=
      Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i e _
      face with
    ⟨-, -, reset⟩ | ⟨n, fresh⟩ | ⟨d, l, hfinal, -, boundary⟩
  · exact q.boundary_ne j f (.resetStart a.1 a.2.1 (.live
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (by intro mu p same; cases same) (by trivial) reset
  · have hold := q.oldStock_framed f
    have framed := q.framed_input f
    have hne := Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j
          (Tile.Construction.Frames.Frozen.tile f q.tile) hold
      (rot f q.dir) (Tile.Construction.Frames.Frozen.label f q.label) framed
    exact hne (fresh.symm)
  · rw [hk] at hfinal
    cases final with
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      have noL := DlyMarks.gate_noL a.1 (Tile.Construction.Passes.Delay.Control.uniformLaunch a.2.1
          ph) j
      apply noL
      rw [← boundary]
      rw [Tile.Construction.Frames.Frozen.label, String.toList_append]
      exact List.mem_append_left _ q.hasL
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      exact q.boundary_ne j f (.route a.1 a.2.1 (.deposit ph bit first false) .tailFork)
        (by intro mu p same; cases same) (by trivial) boundary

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

theorem source_prefix (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ rest, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT" ++ rest := by
  obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  refine ⟨"1." ++ String.ofList rest, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList,
    show "LFT".toList = ['L','F','T'] from rfl,
    show "1.".toList = ['1','.'] from rfl, List.cons_append,
    List.nil_append] using hr

theorem state_head (pre : String) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (hp : StemIn heads (pre ++ "LFT")) :
    StemIn heads (pre ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨rest, hr⟩ := source_prefix s
  rw [hr, ← String.append_assoc]
  exact StemIn.append hp rest

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

theorem north_head (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) := by
  cases g <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.Transition›) <;> cases ‹Parity› <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
      Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> ((
                                                                   focus
                                                                       repeat' (first
                                                                         | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.stemIn_of_check
                                                                             (by decide +kernel)
                                                                         | with_reducible refine Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.state_head _ _ ?_
                                                                         | with_reducible apply Tile.Construction.Family.OwnedCore.StemIn.append)
                                                                       done))

theorem guide_head (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g) := by
  cases g <;> cases p <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> ((
                                                                   focus
                                                                       repeat' (first
                                                                         | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.stemIn_of_check
                                                                             (by decide +kernel)
                                                                         | with_reducible refine Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.state_head _ _ ?_
                                                                         | with_reducible apply Tile.Construction.Family.OwnedCore.StemIn.append)
                                                                       done))

theorem shear_head (s : String) (n : Nat) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  ((
      focus
          repeat' (first
            | exact Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.stemIn_of_check
                (by decide +kernel)
            | with_reducible refine Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.state_head _ _ ?_
            | with_reducible apply Tile.Construction.Family.OwnedCore.StemIn.append)
          done))

/-- The reset-start spelling class is excluded by the original station input
check; no activity or equality of transition contexts is assumed. -/
theorem lift_station_head (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Ns (spellG (tag p s b (inLab en))) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _
      (SourceSeparation.query_canonical p s b en hen) with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact HeadIn.of_stemIn (north_head port)
  · rw [eq]; exact HeadIn.of_stemIn (guide_head q t port)
  · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q t
    rw [← eq] at hr
    exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  · rw [eq]; exact HeadIn.of_stemIn (shear_head _ n)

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

theorem SourceInput.source_ns (q : SourceInput) : SourceNamespace.Ns q.label := by
  cases q with
  | liftStation p s b en hen => exact SourceNamespace.lift_station_head p s b en hen
  | liftRoute p k en hen => exact SourceNamespace.lift_route_head p k en hen
  | copyStation p j mu b en hen => exact SourceNamespace.copy_station_head p j mu b en hen
  | copyRoute p j mu en hen => exact SourceNamespace.copy_route_head p j mu en hen

theorem SourceInput.framed_ns (q : SourceInput) (f : Fin 4) :
    SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label) :=
  HeadIn.append q.source_ns _

theorem SourceInput.framed_hasL (q : SourceInput) (f : Fin 4) :
    'L' ∈ (Tile.Construction.Frames.Frozen.label f q.label).toList := by
  rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
  exact List.mem_append_left _ q.hasL

theorem SourceInput.foreign_false (q : SourceInput) (f : Fin 4)
    (h : 'L' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList ∨
      ¬ SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label)) : False := by
  rcases h with noL | outside
  · exact noL (q.framed_hasL f)
  · exact outside (q.framed_ns f)

theorem SourceInput.q6e_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.q6e_source j t ht _ _ face)

theorem SourceInput.z10b_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.z10b_source j t ht _ _ face)

theorem SourceInput.seam_ne (q : SourceInput) (j : Fin 4) (b : Bool)
    (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j b (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.seam_source j b _ _ face)

/-- Repair-stock transfer preserves the actual full candidate u. Fresh
replacement and P5 replacement forks cannot answer an original source query. -/
theorem SourceInput.star_mem_U0 (q : SourceInput) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (rot f q.dir) = some (Tile.Construction.Frames.Frozen.label f q.label)) :
    u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,_⟩ | ⟨j,b,_,rfl⟩
    · exact original
    · exact (q.seam_ne j b f face).elim
  · obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp fresh
    exact (q.new_ne a j f i _ face).elim

/-- Reverse membership consumes the checked original source stock producer,
which already establishes P5 and deposit-deletion survival for the same tile. -/
theorem SourceInput.framed_mem_star (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  exact Tile.Construction.Intake.DeliveryPrefixStock.lft_mem_star f q.tile q.member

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

/-- A genuine CBP station label is outside every literal source head, in any frame.
The original template/side spelling keeps its physical frame and candidate. -/
theorem station_not_source_ns
    (side : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp side).Index)
    (e : Direction 3) (l : Bool × Tile.Construction.Select.Select.Label)
    (h : (Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e = some l)
    (frame : Fin 4) :
    ¬ SourceNamespace.Ns
      (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Family.SelectSpelling.spell
          side l)) := by
  have hlt := Tile.Construction.Passes.Cbp.FupFace.station_class_lt side i e l h
  unfold Tile.Construction.Family.SelectSpelling.spell Tile.Construction.Frames.Frozen.label
  cases hs : Tile.Construction.Family.SelectSpelling.nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_invalid side l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨tail, rfl⟩ := Tile.Construction.Passes.Cbp.FupFace.template_pre l.1 l.2 hlt x hs
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_bf side tail
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide)

/-- The `bterm` launch spelling already is a bare-north label. -/
theorem bterm_launch_head (side : Fin 4) (parity : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Passes.Out.BtermLiftCbp.HNorth
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm) := by
  fin_cases side <;> cases parity <;> exact ⟨"c43-r1-north", by decide, by decide⟩

/-- A CBP keyed-route label in the source namespace is exactly the `bterm`
launch, which is bare north. All `BF`/`FUP` spellings are separated against the
literal source heads; no global claim about north labels is used. -/
theorem route_source_ns_launch
    (side : Fin 4) (e : Direction 3) (s : String)
    (hroute : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s)
    (frame : Fin 4)
    (hL : SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label frame s)) :
    (∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm) ∧
      Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Passes.Out.BtermLiftCbp.HNorth
          (Tile.Construction.Frames.Frozen.label frame s) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := hroute
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    cases key with
    | bterm =>
      have hs : s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm :=
        hl.symm
      refine ⟨⟨parity, hs⟩, ?_⟩
      rw [hs, Tile.Construction.Frames.Frozen.label]
      exact Tile.Construction.Family.OwnedCore.HeadIn.append (bterm_launch_head side parity) _
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
    | fup =>
      exfalso
      have hl' : s = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ =>
        simp [Tile.Construction.Family.SelectKeyedRoute.spell, String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL

/-- The genuine `bterm` launch alias of a LIFT station label has the original
initial-LU receiving direction `zm`; the alias label is compared, not assumed. -/
theorem liftStation_alias_dir
    (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (p' : Parity)
    (h : Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
        (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
      Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p') :
    en.ind = zm := by
  have hcanon :
      Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) = true :=
    SourceSeparation.query_canonical p s b en hen
  have hcanon' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
      (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
          Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) = true := by
    cases p' <;> decide
  have hspell : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab
      en)) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
          Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) := by
    simpa only [Tile.Construction.Passes.Out.BtermLiftContact.initialLabel,
        Tile.Construction.Passes.Lift.Lift1J.spellG] using h
  have hgamma := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
    Tile.Construction.Family.FStationCodebook.liftFinal _ _ hcanon hcanon' hspell
  have hrecv := (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en hen).2
  calc en.ind = Tile.Construction.Passes.Lift.Lift1J.dirG
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := hrecv.symm
    _ = Tile.Construction.Passes.Lift.Lift1J.dirG (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
        Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) := by
      rw [hgamma]
    _ = zm := rfl

/-- No CBP tile of any side carries an actual LIFT1/COPY receiver label on the
source-framed receiving face. The stationary/route candidate is retained and
classified against the checked query heads; the genuine `bterm`-to-initial-LIFT
alias survives and is excluded by the physical producer `zp`/receiver `zm`
conflict. -/
theorem SourceInput.cbp_ne (q : SourceInput) (side : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).stock)
    (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro hface
  have hqsafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe q.label :=
    Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe q.label q.dir q.receiving
  have hLq : SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label) := q.framed_ns f
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hnat, hlab⟩ :=
    Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i (rot f q.dir)
      (Tile.Construction.Frames.Frozen.label f q.label) hface
  have hL : SourceNamespace.Ns
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          s) := by
    rw [hlab]
    exact hLq
  rcases hnat with hstat | hroute
  · obtain ⟨i', l, hgen, hspell⟩ := hstat
    exact station_not_source_ns side i' _ l hgen _
      (by rwa [← hspell] at hL)
  · obtain ⟨hlaunch, hnorth⟩ :=
      route_source_ns_launch side _ s hroute (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          hL
    obtain ⟨parity, hs⟩ := hlaunch
    have hzp : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side).val)).symm
          (rot f q.dir) = zp :=
      Tile.Construction.Passes.Out.BtermLiftCbp.route_bare_north_face side _ s hroute
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) hnorth
    let p' : Parity := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!parity)
    have hsInit : s = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := by
      rw [hs, ← Tile.Construction.Passes.Out.BtermLiftContact.initialLabel_launch side parity]
    have hsf : Tile.Construction.Travel.TrvComponentOrient.FrameSafe s := by
      rw [hsInit]
      exact Or.inl
        (Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr
          (Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort.lo p'
              Tile.Construction.Passes.Lift.Lft1Control.initial 3))
    obtain ⟨hframe, hbase⟩ :=
      Tile.Construction.Travel.TrvComponentOrient.frame_eq hsf hqsafe hlab
    have hqInit : q.label = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' :=
      hbase.symm.trans hsInit
    have hqzp : q.dir = zp := by
      have hdir : (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side).val)).symm
            (rot f q.dir) = q.dir := by
        rw [hframe]
        simpa only [Tile.Construction.Travel.TrvStationOrient.rot] using
          (Equiv.symm_apply_apply
            (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
                f.val)) q.dir)
      exact hdir.symm.trans hzp
    cases q with
    | liftStation p st b en hen =>
      have hgammaInit :
          Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p st
              b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
            Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := by
        calc Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p
            st b (Tile.Construction.Passes.Lift.Lift1J.inLab en))
            = SourceInput.label (.liftStation p st b en hen) := rfl
          _ = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := hqInit
      have hdirzm := liftStation_alias_dir p st b en hen p' hgammaInit
      exact (by decide : (zm : Direction 3) ≠ zp) (hdirzm.symm.trans hqzp)
    | liftRoute p key en hen =>
      have hshallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) := actual_shallow en hen
      have hne := Tile.Construction.Passes.Out.BtermLiftContact.route_label_ne_initial p' p key
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) hshallow
      apply hne
      calc Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key
              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
          = SourceInput.label (.liftRoute p key en hen) := rfl
        _ = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := hqInit
    | copyStation p j mu b en hen =>
      have hrecv : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvCopy
          (SourceInput.label (.copyStation p j mu b en hen)) en.ind :=
        Or.inl ⟨p, j, mu, b, _, NativeReflection.station_face p b en hen, rfl,
          (NativeReflection.station_recv p b en hen).2⟩
      have hbad := Tile.Construction.Passes.Out.BtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv
    | copyRoute p j mu en hen =>
      have allE := NativeReflection.actual_sub_all en hen
      have hrecv : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvCopy
          (SourceInput.label (.copyRoute p j mu en hen)) en.ind :=
        Or.inr ⟨p, j, mu, _, NativeReflection.route_face en allE, rfl,
          (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en allE).2⟩
      have hbad := Tile.Construction.Passes.Out.BtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv

/-- Every original inventory family is consumed at the exact queried face.
The only retained family is the actual mixed LIFT1/COPY source component. -/
theorem u0_input_fibre (q : SourceInput) (u : PhysicalTile 3 String)
    (member : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock) (f : Fin 4)
    (face : u (rot f q.dir)=some (Tile.Construction.Frames.Frozen.label f q.label)) :
    u=Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨family,member⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp member
  by_cases isF : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.f j
  · obtain ⟨j,rfl⟩ := isF
    exact f_input_fibre q j u member f face
  by_cases isCbp : ∃ side, family=Tile.Construction.Labels.Inventory.Fam.cbp side
  · obtain ⟨side,rfl⟩ := isCbp
    exact (q.cbp_ne side u member f face).elim
  by_cases isEven : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.q6e j
  · obtain ⟨j,rfl⟩ := isEven
    exact (q.q6e_ne j u member f face).elim
  by_cases isCore : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.z10b j
  · obtain ⟨j,rfl⟩ := isCore
    exact (q.z10b_ne j u member f face).elim
  have free := SourceNamespace.regular_free family
    (fun j h => isF ⟨j,h⟩) (fun j h => isEven ⟨j,h⟩)
    (fun j h => isCore ⟨j,h⟩) (fun side h => isCbp ⟨side,h⟩)
  exact (free u member _ _ face (q.framed_ns f)).elim

/-- Exact whole-star fibre for the same original full source tile. Forward
ownership and reverse repair survival are both produced internally. -/
theorem SourceInput.star_fibre (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f q.dir)
      (some (Tile.Construction.Frames.Frozen.label f q.label))={Tile.Construction.Frames.Frozen.tile
                                                      f q.tile} := by
  ext u
  rw [Tile.Construction.Family.Inventory.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨member,face⟩
    exact u0_input_fibre q u (q.star_mem_U0 f u member face) f face
  · rintro rfl
    exact ⟨q.framed_mem_star f,q.framed_input f⟩

/-- Complete receiving fibre of every actually emitted LIFT1 route entry.
The prospective terminal LU is treated by its literal handoff instead. -/
theorem star_lift_route_proof (p : Parity) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
        (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p key (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p
          key en)} :=
  SourceInput.star_fibre (.liftRoute p key en hen) f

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

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyReceiver in
open Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Prefix.DropSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
open Tile.Construction.Family.OwnedCore in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace copyStationTile copyRouteTile) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey) in
open Tile.Construction.Travel.TrvStationOrient (rot) in
theorem solution :
    ∀ (p : Parity) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
        (f : Fin 4),
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p key (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p
          key en)} :=
  @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route_proof
end
