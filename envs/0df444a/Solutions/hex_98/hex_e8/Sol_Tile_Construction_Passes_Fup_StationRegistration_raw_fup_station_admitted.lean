-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:04:09.67381+00:00
-- url     : https://prove2.me/submissions/7978df41-d322-4a77-a402-fd6e1867575c

import Definitions.hex_7b.hex_ee.Def_Tile_Construction_Passes_Fup_RouteShiftBase
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Theorems.hex_25.hex_97.Thm_Tile_Construction_Passes_Fup_StationCheckO_route_o
import Theorems.hex_59.hex_5f.Thm_Tile_Construction_Passes_Fup_StationCheckE_route_e
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_ef.hex_1a.Thm_Tile_Construction_Passes_Fup_CheckRun_fupCheck_true
import Theorems.hex_4e.hex_19.Thm_Tile_Construction_Passes_Fup_RouteTables_prefixTable_head
import Theorems.hex_39.hex_e2.Thm_Tile_Construction_Family_FNs_fanNs_owner
import Theorems.hex_c5.hex_82.Thm_Tile_Construction_Family_FNs_fupNs_owner
import Theorems.hex_02.hex_e0.Thm_Tile_Construction_Passes_Fup_G4SpellInj_spellFam_injective
import Theorems.hex_f2.hex_ea.Thm_Tile_Construction_Passes_Fup_TemplateTables_prefix_route0
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_a1.hex_4a.Thm_Tile_Construction_Passes_Fup_Registration_registered_input
import Theorems.hex_1a.hex_a2.Thm_Tile_Construction_Passes_Fup_G4Faces_handover
import Theorems.hex_0e.hex_99.Thm_Tile_Construction_Passes_Fup_G4Rows_bucketG_shift
import Theorems.hex_30.hex_87.Thm_Tile_Construction_Passes_Fup_Tables_stationTable_head
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Theorems.hex_b1.hex_51.Thm_Tile_Construction_Passes_Fup_RestrictAnchorCert_generated_anchor_nodup
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic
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
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Init.Data.Nat.Lemmas
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Init.Control.Id
import Init.Data.Int.DivMod.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Init.Classical
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Find
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Tactic.NormNum.Result
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Init.Data.BitVec.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Range
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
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

-- source: Tile.ATAM.GlueLift
section

set_option autoImplicit false

namespace Tile

namespace ATAM

namespace GlueLift

open Tile.Geometry

variable {d : ℕ} {SourceLabel TargetLabel : Type*}

theorem liftTile_injective (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota) :
    Function.Injective (liftTile (d := d) iota) := by
  intro a b h
  funext e
  exact Option.map_injective hiota (congrFun h e)

variable [DecidableEq SourceLabel] [DecidableEq TargetLabel]

end GlueLift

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

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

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

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem tile_injective (j : Fin 4) : Function.Injective (tile j) := by
  intro s t h
  funext d
  have hd := congrFun h ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)) d)
  simp only [tile, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (label_injective j) hd

end Tile.Construction.Frames.Frozen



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

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

/-- The identity transition writes the bit it reads. -/
theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

theorem routeLab_state (p : Parity) (l : LR) : IdState (routeLab p l) := by
  unfold routeLab
  split
  · exact True.intro
  · exact True.intro

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.TypedTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

theorem mem_templatesP_station0 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p false false) : faces (relabel (stL p false) m.2) ∈ templatesP p := by
  unfold templatesP stationTiles
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun m => relabel (stL p false) m.2) hm)))

theorem mem_templatesP_route (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈
        templatesP p := by
  unfold templatesP routeTiles
  exact List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (f := fun m => relabel (rtL p) m.2) hm))

theorem station1B_even : station1B .even = true := by decide +kernel

theorem station1B_odd : station1B .odd = true := by decide +kernel

theorem station1B_all (p : Parity) : station1B p = true := by
  cases p
  · exact station1B_even
  · exact station1B_odd

theorem mem_templatesP_station1 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p true true) : faces (relabel (stL p true) m.2) ∈ templatesP p := by
  have ht : relabel (stL p true) m.2 ∈ stationTiles p true :=
    List.mem_map_of_mem (f := fun m => relabel (stL p true) m.2) hm
  have h := List.all_eq_true.mp (station1B_all p) _ ht
  unfold templatesP
  rcases Bool.or_eq_true_iff.mp h with hb | hc
  · exact List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hb⟩)))
  · obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hc
    rw [← of_decide_eq_true he]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hu))

theorem mem_templates0_of {p : Parity} {r : List (Option FLab)} (h : r ∈ templatesP p) : r ∈
    templates0 := by
  unfold templates0
  cases p
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem stationT_mem (p : Parity) (b : Bool) (m : MoveL)
    (hm : m ∈ stationL p b b) : faces (relabel (stL p b) m.2) ∈ templates0 := by
  cases b
  · exact mem_templates0_of (mem_templatesP_station0 p m hm)
  · exact mem_templates0_of (mem_templatesP_station1 p m hm)

theorem route_mem (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈ templates0 :=
  mem_templates0_of (mem_templatesP_route p m hm)

/-- **The station link**: entry `e` of station `b` is the move `m`, and its row holds `m`'s tile. -/
theorem stationT_link (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b) :
    ∃ m ∈ stationL p b b, e = entOf 0 (stL p b) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (stL p b) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact ⟨m, hm, rfl, rowOf_link _ (stationT_mem p b m hm)⟩

theorem firstT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ firstT p) :
    ∃ m ∈ TR, e = entOf (-31) (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hm)))

theorem segT_link (p : Parity) (east : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ segT p east) :
    ∃ m ∈ LoR east ++ WR, e = entOf (-31) (rtL p) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append] at hm ⊢
  cases east <;> rcases hm with hm | hm <;> simp [hm]

theorem headT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ headT p) :
    ∃ m ∈ HR, e = entOf 1 (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inr hm

end Tile.Construction.Passes.Fup.TypedTables



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes inBox_self)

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

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH)

open Tile.Geometry.Shear (shP shear shearGo)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells stBoxes)

open Tile.Construction.Passes.Lift.Lift1StationShear (storeC termC)

open Tile.Geometry.Shear (nsP)

/-- A station cell is the cell of an annotated station entry. -/
theorem station_ent {p : Parity} {b w : Bool} {q : Pt} (hq : q ∈ (stationL p b w).map cellL) :
    ∃ en ∈ ents p b w, en.c = q := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)] at hq
  exact List.mem_map.mp hq

/-- **The `x = 31` face of a station**: the fork `(31,1,0)`, or `z ≥ 6` and `y ≤ 9`. -/
theorem station_hi (p : Parity) (b w : Bool) {q : Pt} (hq : q ∈ (stationL p b w).map cellL)
    (hx : q.1 = 31) : q = (31, 1, 0) ∨ (6 ≤ q.2.2 ∧ q.2.1 ≤ 9) := by
  obtain ⟨en, hen, rfl⟩ := station_ent hq
  exact ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b w).slab en hen).2.2 hx

open Tile.Geometry.Shear (crossDown crossUp Step)

open Tile.Construction.Passes.Lift.Lift1StationShear (readerC loC guideC retC startC runC preS)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Spell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Spell

open Tile.Construction.Passes.Lift.Lift1J (Parity LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab)

open Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Fup.G4SpellInj (Fam toLab tailT spellFam spellFam_injective)

open Tile.Construction.Passes.Fan.SpellInj (Apart)

theorem enc_dec (c : ℕ) (hc : c < 7888) : enc (dec c) = c := by
  unfold dec
  split_ifs
  · show 876 * (c / 876) + enc0 (dec0 (c % 876)) = c
    rw [enc0_dec0 _ (Nat.mod_lt _ (by decide))]
    omega
  · show 7884 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7884 + parityBit .odd = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .odd = c
    simp only [parityBit]
    omega

theorem fixOf_fam (j : Fin 9) (p : Parity) (k : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (fixOf k))) := by
  unfold fixOf
  split <;> ((
                first
                    | exact ⟨.lo _ _ _, rfl⟩
                    | exact ⟨.ln _ _ _, rfl⟩
                    | exact ⟨.bi _ _, rfl⟩
                    | exact ⟨.cp _ _, rfl⟩
                    | exact ⟨.branch _ _ _, rfl⟩
                    | exact ⟨.q _ _ _, rfl⟩
                    | exact ⟨.d _ _ _, rfl⟩
                    | exact ⟨.sa _ _ _, rfl⟩
                    | exact ⟨.gIn _ _, rfl⟩
                    | exact ⟨.gEdge _ _ _, rfl⟩
                    | exact ⟨.gFork _ _, rfl⟩
                    | exact ⟨.reset _ _, rfl⟩
                    | exact ⟨.store _ _ _ _, rfl⟩
                    | exact ⟨.np _ _ _ _, rfl⟩
                    | exact ⟨.jog _ _ _ _, rfl⟩
                    | exact ⟨.drop _ _ _ _, rfl⟩
                    | exact ⟨.rep _ _ _ _, rfl⟩
                    | exact ⟨.ret _ _ _ _, rfl⟩
                    | exact ⟨.bridge _ _ _ _ _, rfl⟩
                    | exact ⟨.shNp _ _ _ _ _, rfl⟩
                    | exact ⟨.shRet _ _ _ _ _, rfl⟩
                    | exact ⟨.tEdge _ _ _, rfl⟩
                    | exact ⟨.tFork _ _, rfl⟩
                    | exact ⟨.lStart _ _ _, rfl⟩
                    | exact ⟨.lEdge _ _ _ _, rfl⟩
                    | exact ⟨.wIn _ _, rfl⟩
                    | exact ⟨.wEdge _ _ _, rfl⟩
                    | exact ⟨.wArr _ _, rfl⟩
                    | exact ⟨.uStart _ _, rfl⟩
                    | exact ⟨.hEdge _ _ _, rfl⟩
                    | exact ⟨.shLow _ _ _ _ _, rfl⟩
                    | exact ⟨.shHead _ _ _ _, rfl⟩
                    | exact ⟨.fanLn _, rfl⟩))

theorem rdrOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (rdrOf p r))) := by
  unfold rdrOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | exact fixOf_fam j p _

theorem prvOf_fam (j : Fin 9) (p : Parity) (b : Bool) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.prv p idS b (prvOf p b r))) := by
  unfold prvOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | (cases p <;> dsimp only [termOf] <;> (try split_ifs) <;> ((
                                                                   first
                                                                       | exact ⟨.lo _ _ _, rfl⟩
                                                                       | exact ⟨.ln _ _ _, rfl⟩
                                                                       | exact ⟨.bi _ _, rfl⟩
                                                                       | exact ⟨.cp _ _, rfl⟩
                                                                       | exact ⟨.branch _ _ _, rfl⟩
                                                                       | exact ⟨.q _ _ _, rfl⟩
                                                                       | exact ⟨.d _ _ _, rfl⟩
                                                                       | exact ⟨.sa _ _ _, rfl⟩
                                                                       | exact ⟨.gIn _ _, rfl⟩
                                                                       | exact ⟨.gEdge _ _ _, rfl⟩
                                                                       | exact ⟨.gFork _ _, rfl⟩
                                                                       | exact ⟨.reset _ _, rfl⟩
                                                                       | exact ⟨.store _ _ _ _, rfl⟩
                                                                       | exact ⟨.np _ _ _ _, rfl⟩
                                                                       | exact ⟨.jog _ _ _ _, rfl⟩
                                                                       | exact ⟨.drop _ _ _ _, rfl⟩
                                                                       | exact ⟨.rep _ _ _ _, rfl⟩
                                                                       | exact ⟨.ret _ _ _ _, rfl⟩
                                                                       | exact ⟨.bridge _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shNp _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shRet _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.tEdge _ _ _, rfl⟩
                                                                       | exact ⟨.tFork _ _, rfl⟩
                                                                       | exact ⟨.lStart _ _ _, rfl⟩
                                                                       | exact ⟨.lEdge _ _ _ _, rfl⟩
                                                                       | exact ⟨.wIn _ _, rfl⟩
                                                                       | exact ⟨.wEdge _ _ _, rfl⟩
                                                                       | exact ⟨.wArr _ _, rfl⟩
                                                                       | exact ⟨.uStart _ _, rfl⟩
                                                                       | exact ⟨.hEdge _ _ _, rfl⟩
                                                                       | exact ⟨.shLow _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shHead _ _ _ _, rfl⟩
                                                                       | exact ⟨.fanLn _, rfl⟩)))

theorem routeOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inr (p, .D, routeOf r)) := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_west r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerT r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerF r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_head r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shH r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_218 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_219 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_220 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_221 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_222 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_westIn r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))

theorem decP_fam (j : Fin 9) (p : Parity) (r : ℕ) : ∃ f, toLab f = .pass j (decP p r) := by
  unfold decP
  split_ifs
  all_goals first
    | exact rdrOf_fam j p _
    | exact prvOf_fam j p _ _
    | exact routeOf_fam j p _

theorem dec0_fam (j : Fin 9) (n : ℕ) : ∃ f, toLab f = .pass j (dec0 n) := by
  unfold dec0
  split_ifs
  all_goals exact decP_fam j _ _

/-- **Every code but FAN's two launch codes decodes to a family member.** -/
theorem dec_fam (c : ℕ) (hc : c < 7888) (h1 : c ≠ 7884) (h2 : c ≠ 7885) : ∃ f, toLab f = dec c := by
  unfold dec
  split_ifs
  all_goals first
    | exact dec0_fam _ _
    | (exfalso; omega)
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))

/-- **`tailG` is injective on the FUP codes** (G4-d through the decoder). -/
theorem tailG_inj (a b : Fin 7888) (ha1 : a.val ≠ 7884) (ha2 : a.val ≠ 7885) (hb1 : b.val ≠ 7884)
    (hb2 : b.val ≠ 7885) (h : tailG a = tailG b) : a = b := by
  obtain ⟨f, hf⟩ := dec_fam a.val a.isLt ha1 ha2
  obtain ⟨g, hg⟩ := dec_fam b.val b.isLt hb1 hb2
  unfold tailG at h
  rw [← hf, ← hg] at h
  have hfg : f = g := @spellFam_injective f g h
  subst hfg
  have hd : dec a.val = dec b.val := hf.symm.trans hg
  have he := congrArg enc hd
  rw [enc_dec _ a.isLt, enc_dec _ b.isLt] at he
  exact Fin.ext he

end Tile.Construction.Passes.Fup.G4Spell



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG bucketG_shift getD_of_lt tlab_occ enc0_lu_lt)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel

theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel

theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel

theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0

theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1

theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR

theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0

theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1

theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **The row condition of every pass-`0` face** (`PassDriverFupRowShift.rowShift_census` on the
encoded stock): the LU tile's `zm` face is the designed exception; the head's last `zp` face keeps
its receivers before the last pass. -/
theorem rowShiftG_census (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (i : ℕ) :
    (i = 4 ∧ (r = 0 ∨ r = 433)) ∨ RowShiftG (876 * j) r i := by
  by_cases hex : i = 4 ∧ (r = 0 ∨ r = 433)
  · exact Or.inl hex
  right
  have hj9 : j < 9 := by omega
  unfold RowShiftG recvG
  rw [Nat.add_comm r (876 * j)]
  by_cases h0 : c0 r i = 0
  · have h1 : codeG (876 * j + r) i = 0 := by
      rw [codeG_shift j hj9 r i hr (Or.inr (by omega)), if_pos h0]
    have h2 : codeG r i = 0 := by rw [codeG_base r i hr, h0]
    rw [h1, h2]
    simp
  · have hju : j < 8 ∨ c0 r i ≤ 876 := by
      by_cases hl : 877 ≤ c0 r i
      · left
        rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, ht, -⟩
        · omega
        · omega
        · have := (launch_face r i hr _ ht rfl).2
          omega
      · right
        omega
    have hexc : ∀ r', r' < 876 → c0 r' (oppI i) ≠ c0 r i + 876 :=
      fun r' hr' heq => hex (handover r r' i hr hr' h0 heq)
    have hw : codeG (876 * j + r) i = c0 r i + 876 * j := by
      rw [codeG_shift j hj9 r i hr hju, if_neg h0]
    have hv := codeG_base r i hr
    rw [hw, hv, if_neg (show c0 r i + 876 * j ≠ 0 by omega), if_neg h0]
    exact bucketG_shift j r i (oppI i) hj9 hr h0 hju hexc

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

/-- A receiver fibre from the bucket law alone: a row is in the bucket of a code exactly when its
face in the direction carries that code.  No Bool check of the buckets is involved. -/
theorem mem_rowBucketFiber_iff_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code)
    (port : GluePort Label) (tile : PhysicalTile) :
    tile ∈ rowBucketFiber inventoryTileAt faceCode buckets port ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hc, hb⟩ := (hspec _ i).1 hi
    exact ⟨inventoryTileAt_mem i hc, faceCode_injective hb⟩
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (tileSet_inventory_iff _).1 htile
    exact ⟨i, (hspec _ i).2 ⟨hi, by rw [hport]⟩, rfl⟩

/-- The port graph of one direction from the bucket law of a bucket array. -/
theorem directionEntries_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_spec direction buckets hspec
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.RestrictPhysicalCore
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictPhysicalCore

open Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RestrictCodeCore

theorem faceCode_decodePort (c : Nat) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

/-- Every stock row's codes are below `7889` (`Tile.Construction.Passes.Fup.G4Rows.codeG_lt`), so
each decodes and recovers; no row is evaluated. -/
theorem sourceRowsRecover_checked : sourceRowsRecoverB = true := by
  unfold sourceRowsRecoverB
  rw [List.all_eq_true]
  intro r hr
  rw [decide_eq_true_eq]
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hr
  have hs' : s < 7886 := by
    have hl : tileRows.length = 7886 := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_length
    omega
  have h := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_get? s hs'
  change tileRows[s]? = _ at h
  rw [List.getElem?_eq_getElem hs] at h
  rw [Option.some.inj h]
  show (⟨faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 0)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 1)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 2)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 3)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 4)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 5))⟩ : TileRow) = _
  simp only [faceCode_decodePort _ (Tile.Construction.Passes.Fup.G4Rows.codeG_lt s _)]

theorem sourceRowsRecover (r : TileRow) (hr : r ∈ tileRows) :
    codesOfPhysical r.toPhysical = r := by
  have h := List.all_eq_true.mp sourceRowsRecover_checked r hr
  exact of_decide_eq_true h

theorem nodup_of_map_nodup {α β : Type} (xs : List α) (f : α → β)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      constructor
      · intro hx
        exact h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · exact ih h.2

theorem physicalAnchor_toPhysical (r : TileRow) (hr : r ∈ tileRows) :
    physicalAnchor r.toPhysical = anchorCode r := by
  rw [physicalAnchor, sourceRowsRecover r hr]

theorem physicalRows_nodup
    (hanchors : (tileRows.map anchorCode).Nodup) :
    (tileRows.map TileRow.toPhysical).Nodup := by
  have hmap : (tileRows.map TileRow.toPhysical).map physicalAnchor =
      tileRows.map anchorCode := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    exact physicalAnchor_toPhysical r hr
  have hphysical :
      ((tileRows.map TileRow.toPhysical).map physicalAnchor).Nodup := by
    rw [hmap]
    exact hanchors
  exact nodup_of_map_nodup _ _ hphysical

end Tile.Construction.Passes.Fup.RestrictPhysicalCore



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have h := directionEntries_of_spec direction (directionRows direction)
    (mem_directionRows direction)
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact h

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

/-- **The receiver index is exactly the port graph of the FUP stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT headT stationT_link firstT_link segT_link headT_link stationT_mem route_mem)

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

theorem row_lt_of_get {r : ℕ} {x : List (Option FLab)} (h : templates0[r]? = some x) : r < 876 := by
  rw [← templates0_length]
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getElem?_eq_none hc] at h
  cases h

theorem stationT_row_lt (p : Parity) (b : Bool) : ∀ e ∈ stationT p b, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := stationT_link p b e he
  exact row_lt_of_get h

theorem firstT_row_lt (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := firstT_link p e he
  exact row_lt_of_get h

theorem segT_row_lt (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := segT_link p east e he
  exact row_lt_of_get h

theorem headT_row_lt (p : Parity) : ∀ e ∈ headT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := headT_link p e he
  exact row_lt_of_get h

theorem rowOf_faces {t u : PhysicalTile 3 FLab} {k : ℕ} (hmem : faces t ∈ templates0)
    (h : rowOf t = k) (hu : allT[k]? = some u) : faces u = faces t := by
  have h1 := rowOf_link t hmem
  rw [h, templates0_eq, List.getElem?_map, hu] at h1
  exact Option.some.inj h1

theorem rowOf_ne_of {t u : PhysicalTile 3 FLab} {k i : ℕ} (hmem : faces t ∈ templates0)
    (hu : allT[k]? = some u) (hne : (faces t).getD i none ≠ (faces u).getD i none) : rowOf t ≠ k :=
  fun h => hne (by rw [rowOf_faces hmem h hu])

theorem allT_route (p : Parity) (i : ℕ) (hi : i < 225) : allT[resetIdx p + i]? =
    (routeTiles p)[i]? := by
  cases p
  · show allT[208 + i]? = _
    rw [allT_even (208 + i) (by omega)]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_e01]; omega), len_e01, Nat.add_sub_cancel_left]
  · rw [show resetIdx .odd + i = 433 + (218 + i) by show 651 + i = 433 + (218 + i); omega, allT_odd]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_o01]; omega), len_o01, Nat.add_sub_cancel_left]

theorem faceB_spec {i : ℕ} {f : FLab → Bool} {o : Option (PhysicalTile 3 FLab)}
    (h : faceB i f o = true) :
    ∃ u, o = some u ∧ ∃ x, (faces u).getD i none = some x ∧ f x = true := by
  match o, h with
  | some u, h =>
    refine ⟨u, rfl, ?_⟩
    cases hx : (faces u).getD i none with
    | none => simp only [faceB, hx, Bool.false_eq_true] at h
    | some x =>
      simp only [faceB, hx] at h
      exact ⟨x, rfl, h⟩
  | none, h => cases h

theorem lastCk (p : Parity) : faceB 5 isLaunch (routeTiles p)[224]? = true := by
  cases p <;> decide +kernel

theorem launchCkLU (p : Parity) : faceB 4 isLUd (stationTiles p false)[0]? = true := by
  cases p <;> decide +kernel

theorem isLaunch_rtL (p : Parity) (l : LR) (hl : l ≠ .launch) : isLaunch (rtL p l) = false := by
  unfold rtL
  split
  · rfl
  · cases l <;> first | rfl | exact absurd rfl hl

theorem rtL_ne_lu (p : Parity) (l : LR) : isLUd (rtL p l) = false := by
  have hlo : isLoLab (rtL p l) = false := by
    unfold rtL
    split
    · rfl
    · rfl
  have hne : ∀ q : Parity, rtL p l ≠ luLab q := fun q h => by
    have h' := congrArg isLoLab h
    rw [hlo] at h'
    cases h'
  unfold isLUd
  rw [decide_eq_false (hne .even), decide_eq_false (hne .odd)]
  rfl

theorem noLaunch_TR : noLaunchB TR = true := by decide +kernel

theorem noLaunch_LoR (east : Bool) : noLaunchB (LoR east) = true := by cases east <;> decide +kernel

theorem noLaunch_WR : noLaunchB WR = true := by decide +kernel

theorem noLaunch_HR : noLaunchB HR.dropLast = true := by decide +kernel

theorem noLaunch_of {l : List MoveR} (h : noLaunchB l = true) {m : MoveR} (hm : m ∈ l) :
    m.2 zp ≠ some LR.launch :=
  of_decide_eq_true (List.all_eq_true.mp h m hm)

/-- A launch template's `zp` face is not that of a tile without launch labels. -/
theorem rowOf_ne_last {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) : rowOf t ≠ lastIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (lastCk p)
  rw [← allT_route p 224 (by decide)] at hu
  refine rowOf_ne_of (i := 5) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem rowOf_ne_launch {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 4 none = some y → isLUd y = false) : rowOf t ≠ launchIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU p)
  rw [← allT_launch p] at hu
  refine rowOf_ne_of (i := 4) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem st_noLaunch (p : Parity) (b : Bool) (t' : PhysicalTile 3
    Tile.Construction.Passes.Lift.Lift1J.LL) :
    ∀ y, (faces (relabel (stL p b) t')).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (t' zp).map (stL p b) = some y at hy
  cases hl : t' zp with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; rfl

theorem rt_noLaunch (p : Parity) (m : MoveR) (hm : m.2 zp ≠ some LR.launch) :
    ∀ y, (faces (relabel (rtL p) m.2)).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (m.2 zp).map (rtL p) = some y at hy
  cases hl : m.2 zp with
  | none => rw [hl] at hy; cases hy
  | some l =>
    rw [hl] at hy
    cases hy
    exact isLaunch_rtL p l fun h => hm (by rw [hl, h])

theorem rt_noLU (p : Parity) (t' : PhysicalTile 3 LR) :
    ∀ y, (faces (relabel (rtL p) t')).getD 4 none = some y → isLUd y = false := by
  intro y hy
  change (t' zm).map (rtL p) = some y at hy
  cases hl : t' zm with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; exact rtL_ne_lu p l

/-- Both launch rows, for a tile without launch labels on `zp`. -/
theorem rowOf_ne_lasts {t : PhysicalTile 3 FLab} (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) :
    rowOf t ≠ 432 ∧ rowOf t ≠ 875 :=
  ⟨rowOf_ne_last .even hmem ht, rowOf_ne_last .odd hmem ht⟩

theorem stationT_row_ne (p : Parity) (b : Bool) :
    ∀ e ∈ stationT p b, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  exact rowOf_ne_lasts (stationT_mem p b m hm) (st_noLaunch p b m.2)

theorem route_mem_TR (p : Parity) {m : MoveR} (hm : m ∈ TR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm))))

theorem route_mem_seg (p : Parity) (east : Bool) {m : MoveR} (hm : m ∈ LoR east ++ WR) :
    faces (relabel (rtL p) m.2) ∈ templates0 :=
  route_mem p m (by
    simp only [List.mem_append] at hm ⊢
    cases east <;> rcases hm with hm | hm <;> simp [hm])

theorem route_mem_HR (p : Parity) {m : MoveR} (hm : m ∈ HR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inr hm)

theorem firstT_row_ne (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact rowOf_ne_lasts (route_mem_TR p hm) (rt_noLaunch p m (noLaunch_of noLaunch_TR hm))

theorem segT_row_ne (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠
    875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have hn : m.2 zp ≠ some LR.launch := by
    rcases List.mem_append.mp hm with h | h
    · exact noLaunch_of (noLaunch_LoR east) h
    · exact noLaunch_of noLaunch_WR h
  exact rowOf_ne_lasts (route_mem_seg p east hm) (rt_noLaunch p m hn)

theorem mem_dropLast_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {b : β}, b ∈ (l.map f).dropLast → ∃ a ∈ l.dropLast, f a = b
  | [], b, h => by
    change b ∈ [] at h
    cases h
  | [_], b, h => by
    change b ∈ [] at h
    cases h
  | a :: a' :: l, b, h => by
    change b ∈ f a :: ((a' :: l).map f).dropLast at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨a, ?_, rfl⟩
      show a ∈ a :: (a' :: l).dropLast
      exact List.mem_cons.mpr (Or.inl rfl)
    · obtain ⟨c, hc, rfl⟩ := mem_dropLast_map f (a' :: l) h
      refine ⟨c, ?_, rfl⟩
      show c ∈ a :: (a' :: l).dropLast
      exact List.mem_cons_of_mem _ hc

theorem headT_dropLast_row_ne (p : Parity) :
    ∀ e ∈ (headT p).dropLast, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  unfold headT at he
  obtain ⟨m, hm, rfl⟩ := mem_dropLast_map _ HR he
  exact rowOf_ne_lasts (route_mem_HR p (List.dropLast_subset _ hm))
    (rt_noLaunch p m (noLaunch_of noLaunch_HR hm))

/-- No route tile sits at an LU row. -/
theorem route_row_ne_lu (p : Parity) (m : MoveR) (hmem : faces (relabel (rtL p) m.2) ∈ templates0) :
    rowOf (relabel (rtL p) m.2) ≠ 0 ∧ rowOf (relabel (rtL p) m.2) ≠ 433 :=
  ⟨rowOf_ne_launch .even hmem (rt_noLU p m.2), rowOf_ne_launch .odd hmem (rt_noLU p m.2)⟩

theorem firstT_row_ne_lu (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_TR p hm)

theorem segT_row_ne_lu (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠
    433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_seg p east hm)

theorem headT_row_ne_lu (p : Parity) : ∀ e ∈ headT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_HR p hm)

theorem luPos_all (p : Parity) (b : Bool) : luPosB p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- A station entry at an LU row is the launch tile `(-1,1,1)`. -/
theorem stationT_lu_cell (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b)
    (hr : e.2.2.2 = 0 ∨ e.2.2.2 = 433) : e.1 = -1 ∧ e.2.1 = 1 ∧ e.2.2.1 = 1 := by
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  have hmem := stationT_mem p b m hm
  -- the tile's `zm` face is the LU input of the template at its row
  have hlu : ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
    have key : ∀ q : Parity, rowOf (relabel (stL p b) m.2) = launchIdx q →
        ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
      intro q hq
      obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU q)
      rw [← allT_launch q] at hu
      rw [← rowOf_faces hmem hq hu]
      exact ⟨x, hx, hl⟩
    rcases hr with h | h
    · exact key .even h
    · exact key .odd h
  obtain ⟨y, hy, hl⟩ := hlu
  change (m.2 zm).map (stL p b) = some y at hy
  have hc := List.all_eq_true.mp (luPos_all p b) m hm
  cases hz : m.2 zm with
  | none => rw [hz] at hy; cases hy
  | some l =>
    rw [hz] at hy
    cases hy
    rw [hz] at hc
    simp only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    refine ⟨?_, hc.2.1, hc.2.2⟩
    show m.1 0 + 0 = -1
    rw [Int.add_zero]
    exact hc.1

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.Check
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm zp)

theorem mem_dirs : ∀ d : Direction 3, d ∈ dirs := by decide

theorem idx_lt : ∀ d : Direction 3, idx d < 6 := by decide

theorem idx_opposite : ∀ d : Direction 3, idx d.opposite = oppIdx (idx d) := by decide

theorem dirOf_idx : ∀ d : Direction 3, dirOf (idx d) = some d := by decide

theorem toPhysical_code (r : TileRow) (d : Direction 3) :
    r.toPhysical d = decodePort (code r d) := by
  simp only [TileRow.toPhysical, Tile.Construction.Passes.Fup.PieceGenerated.mk, code]
  split_ifs <;> rfl

theorem decodePort_some {n : Nat} {l : Label} (h : decodePort n = some l) : n = l.val + 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    by_cases hn : n < 7888
    · simp only [decodePort, dif_pos hn, Option.some.injEq] at h
      subst h
      rfl
    · simp only [decodePort, dif_neg hn] at h
      cases h

theorem rowsOK_nth : ∀ (m : Nat) (rs : List TileRow) (n : Nat), rowsOK m rs n = true →
    ∀ k, k < m → rowOK (nth rs k blank) (n / 8 ^ k % 8) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ + 1, [], _, h, _, _ => by simp [rowsOK] at h
  | m + 1, r :: rs, n, h, k, hk => by
    simp only [rowsOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa [nth] using h.1
    | succ k =>
      have := rowsOK_nth m rs (n / 8) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa [nth] using this

/-- **(C1) at a row**: every row `k < 7884` has an input face, and every other nonblank face sets
its own bit in the mask of its label. -/
theorem out_mask (hc : fupCheck = true) (k : Nat) (hk : k < 7884) :
    ∃ p, predOf k = some p ∧ ∀ (d : Direction 3) (l : Label), rowTile k d = some l → d ≠ p →
      bit (maskOf l.val) (idx d) = true := by
  simp only [fupCheck, Bool.and_eq_true] at hc
  obtain ⟨hrows, -⟩ := hc
  have hr := rowsOK_nth 7884 tileRows predNat hrows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hp6, hfaces⟩ := hr
  have hsome : ∃ p, dirOf ((predNat / 8 ^ k % 8)) = some p := by
    generalize (predNat / 8 ^ k % 8) = n at hp6 ⊢
    match n, hp6 with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
    | 5, _ => exact ⟨_, rfl⟩
    | n + 6, h => exact absurd h (by omega)
  obtain ⟨p, hp⟩ := hsome
  refine ⟨p, hp, ?_⟩
  intro d l hl hdp
  have hf := hfaces d (mem_dirs d)
  unfold rowTile at hl
  rw [toPhysical_code] at hl
  have hcode := decodePort_some hl
  have hip : idx d ≠ (predNat / 8 ^ k % 8) := by
    intro h
    apply hdp
    have := dirOf_idx d
    rw [h, hp] at this
    exact (Option.some.inj this).symm
  simp only [faceOK, hcode, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (h0 | h1) | h2
  · omega
  · exact absurd h1 hip
  · simpa using h2

/-- **(C2)**: no mask has two opposite bits. -/
theorem pair_free (hc : fupCheck = true) (c : Nat) (hc' : c < 7888) (g : Nat) (hg : g < 6) :
    ¬ (bit (maskOf c) g = true ∧ bit (maskOf c) (oppIdx g) = true) := by
  simp only [fupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 c hc'
  simp only [pairFree, List.all_eq_true, List.mem_range] at h
  have h' := h g hg
  rintro ⟨h1, h2⟩
  rw [h1, h2] at h'
  exact absurd h' (by decide)

/-- **Soundness of `fupCheck`**: if row `k` carries label `l` on a non-input face `d` and row `k'`
carries `l` on `d.opposite`, then the input face of row `k'` is `d.opposite`. -/
theorem child_input (hc : fupCheck = true) {k k' : Nat} (hk : k < 7884) (hk' : k' < 7884)
    {p : Direction 3} (hp : predOf k = some p) {d : Direction 3} {l : Label}
    (hd : rowTile k d = some l) (hdp : d ≠ p) (hd' : rowTile k' d.opposite = some l) :
    predOf k' = some d.opposite := by
  obtain ⟨p0, hp0, hk0⟩ := out_mask hc k hk
  rw [hp] at hp0
  cases hp0
  have h1 := hk0 d l hd hdp
  obtain ⟨p', hp', hk1⟩ := out_mask hc k' hk'
  by_cases he : d.opposite = p'
  · rw [hp', he]
  · exfalso
    have h2 := hk1 d.opposite l hd' he
    rw [idx_opposite] at h2
    exact pair_free hc l.val l.isLt (idx d) (idx_lt d) ⟨h1, h2⟩

end Tile.Construction.Passes.Fup.Check



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

/-- The excluded rows are FAN's two typed launch rows (the stock is the FUP rows, then these
two). -/
theorem excludedRows_eq : excludedRows =
    [Tile.Construction.Passes.Fup.G4Rows.encodeRow
        (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even),
      Tile.Construction.Passes.Fup.G4Rows.encodeRow
          (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd)] := by
  unfold excludedRows
  change (Tile.Construction.Passes.Fup.G4Rows.stockRowsT.map
      Tile.Construction.Passes.Fup.G4Rows.encodeRow).drop 7884 = _
  first
    | rw [List.drop_map]
    | rw [← List.map_drop]
  rw [Tile.Construction.Passes.Fup.G4Rows.stockRowsT_def,
    List.drop_left' Tile.Construction.Passes.Fup.G4Rows.fupRows_length] <;> rfl

theorem excludedTiles_card : excludedTiles.card = 2 := by
  unfold excludedTiles
  rw [excludedRows_eq]
  decide +kernel

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fup.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.G4Spell (tailG tailG_inj)

theorem fup_fan_ne (x y : String) :
    "c43-r1-FUP" ++ x ≠ "c43-r1-FAN" ++ y := by
  intro h
  have hchar := congrArg (fun s : String => s.toList[8]?) h
  simp [String.toList_append] at hchar

theorem fup_ne_fanEven (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanEven side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanEven, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fup_ne_fanOdd (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanOdd side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanOdd, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fanEven_ne_fanOdd (side : Fin 4) : fanEven side ≠ fanOdd side := by
  fin_cases side <;> decide

theorem labelName_injective (side : Fin 4) : Function.Injective (labelName side) := by
  intro i j h
  by_cases hie : i.val = 7884
  · by_cases hje : j.val = 7884
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 7885
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailG j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailG j) hf.symm)
  · by_cases hio : i.val = 7885
    · by_cases hje : j.val = 7884
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 7885
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailG j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG j) hf.symm)
    · by_cases hje : j.val = 7884
      · have hf : fupPrefix side ++ tailG i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailG i) hf)
      · by_cases hjo : j.val = 7885
        · have hf : fupPrefix side ++ tailG i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG i) hf)
        · have hf : tailG i = tailG j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailG_inj i j hie hio hje hjo hf

end Tile.Construction.Passes.Fup.String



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

theorem stationTable_hi_face_one : ∀ (p b : Bool),
    ∀ e ∈ stationTable 0 p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) := by
  intro p b e he hx
  exact Tile.Construction.Passes.Fup.Cells.station_hi _ b b (stationTable_mem0 he) hx

theorem stationTable_hi_face : ∀ (j : Fin 9) (p b : Bool),
    ∀ e ∈ stationTable j p b, e.cell.1 = 31 →
      e.cell = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ e.cell.2.2 ∧ e.cell.2.1 ≤ 9) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact forall_shiftEntries
    (P := fun c => c.1 = 31 → c = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9))
    (stationTable_hi_face_one p b)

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

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

/-- Only the spine of the piece is read (no row). -/
theorem segTable_ne_nil (p east : Bool) : segTable 0 p east ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> cases east <;> decide +kernel

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  unfold segRow
  rw [segTable_shift j p east]
  exact headD_row_shift _ _ (segTable_ne_nil p east)

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.RouteShiftBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.TypedRows (stationT_row_lt firstT_row_lt segT_row_lt headT_row_lt stationT_row_ne firstT_row_ne segT_row_ne headT_dropLast_row_ne mem_dropLast_map)

theorem rawRouteCheck_eq : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = rawRouteCheckG stockR occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, rawRouteCheckG]
      rw [rawRouteCheck_eq (current.cell :: occupied) (next :: rest)]
      rfl

theorem list_map_add_inj (n : ℕ) : ∀ {a b : List ℕ}, a.map (· + n) = b.map (· + n) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Nat.add_right_cancel h.1, list_map_add_inj n h.2]

theorem map_add_inj (n : ℕ) {a b : Array ℕ} (h : a.map (· + n) = b.map (· + n)) : a = b := by
  apply Array.toList_inj.mp
  have h' := congrArg Array.toList h
  simp only [Array.toList_map] at h'
  exact list_map_add_inj n h'

theorem map_add_singleton (n k : ℕ) : (#[k] : Array ℕ).map (· + n) = #[k + n] := by simp

theorem map_add_empty (n : ℕ) : (#[] : Array ℕ).map (· + n) = #[] := by simp

theorem decide_map_add_singleton (n k : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[k + n]) = decide (a = #[k]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_singleton]),
    fun h => by rw [h, map_add_singleton]⟩

theorem decide_map_add_empty (n : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[]) = decide (a = #[]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_empty]),
    fun h => by rw [h, map_add_empty]⟩

theorem ShiftOKG.mono {R : ℕ → Direction 3 → Array ℕ} {n : ℕ} {occ occ' : List Cell}
    {e : Entry}
    (hs : ∀ c ∈ occ, c ∈ occ') (h : ShiftOKG R n occ e) : ShiftOKG R n occ' e :=
  fun d => (h d).imp (hs _) id

theorem step_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c x c' x' : Entry) (hc : c'.cell = c.cell) (hcr : c'.row = c.row + n)
    (hx : x'.cell = x.cell) (hxr : x'.row = x.row + n) (h : ShiftOKG R n occupied c) :
    (decide (cellNbr c'.cell (cellDir c'.cell x'.cell) = x'.cell) &&
      decide (x'.cell ∉ occupied) &&
      decide (R c'.row (cellDir c'.cell x'.cell) = #[x'.row])) =
    (decide (cellNbr c.cell (cellDir c.cell x.cell) = x.cell) &&
      decide (x.cell ∉ occupied) &&
      decide (R c.row (cellDir c.cell x.cell) = #[x.row])) := by
  rw [hc, hcr, hx, hxr]
  rcases h (cellDir c.cell x.cell) with h | h
  · by_cases hn : cellNbr c.cell (cellDir c.cell x.cell) = x.cell
    · have hm : x.cell ∈ occupied := hn ▸ h
      simp only [hm, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hn, decide_false, Bool.false_and]
  · rw [h, decide_map_add_singleton]

theorem faces_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c c' : Entry) (dir : Direction 3) (hcell : c'.cell = c.cell) (hrow : c'.row = c.row + n)
    (h : ShiftOKG R n occupied c) :
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c'.cell d ∈ occupied) ||
        decide (R c'.row d = #[])) =
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c.cell d ∈ occupied) ||
        decide (R c.row d = #[])) := by
  rw [hcell, hrow]
  refine congrArg (List.all (directions 3)) (funext fun d => ?_)
  rcases h d with h | h
  · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
  · rw [h, decide_map_add_empty]

/-- **Route checks transport along a row shift.**  Shifting every stock row of a route by
`n` keeps its cells, so the check of the shifted route reads the same cells and, at every
tile but the last, the receivers shifted by `n` on the faces it reads. -/
theorem rawRouteCheckG_shiftEntries (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) :
    ∀ (occupied : List Cell) (route : List Entry),
    (∀ e ∈ route.dropLast, ShiftOKG R n occupied e) →
    rawRouteCheckG R occupied (shiftEntries n route) = rawRouteCheckG R occupied route
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | occupied, current :: next :: rest, h => by
      have hc : ShiftOKG R n occupied current := h current (by simp)
      have hr : ∀ e ∈ (next :: rest).dropLast, ShiftOKG R n (current.cell :: occupied) e :=
        fun e he => (h e (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he)).mono
          (fun _ hm => List.mem_cons_of_mem _ hm)
      have ih := rawRouteCheckG_shiftEntries R n (current.cell :: occupied) (next :: rest) hr
      change rawRouteCheckG R occupied
        (shiftEntry n current :: shiftEntry n next :: shiftEntries n rest) = _
      simp only [rawRouteCheckG]
      rw [step_shiftG R n occupied current next (shiftEntry n current) (shiftEntry n next)
          rfl rfl rfl rfl hc,
        faces_shiftG R n occupied current (shiftEntry n current) _ rfl rfl hc, ← ih]
      rfl

/-- A route that ends in an exit, shifted. -/
theorem rawRouteCheck_shift_append (n : ℕ) (occupied : List Cell) (t : List Entry) (x : Entry)
    (h : ∀ e ∈ t, ShiftOK n occupied e) (h0 : rawRouteCheck occupied (t ++ [x]) = true) :
    rawRouteCheck occupied (shiftEntries n t ++ [shiftEntry n x]) = true := by
  have hs : shiftEntries n t ++ [shiftEntry n x] = shiftEntries n (t ++ [x]) := by
    simp only [shiftEntries, List.map_append, List.map_cons, List.map_nil]
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [hs, rawRouteCheckG_shiftEntries stockR n occupied (t ++ [x])
    (by rw [List.dropLast_concat]; exact h), h0]

theorem prefixExit_shift (j : Fin 9) (p : Bool) :
    prefixExit j p = shiftEntry (876 * j.val) (prefixExit 0 p) := by
  change ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p true) =
    ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p true + 876 * j.val)
  rw [segRow_shift]

/-- A fact about every body entry, from the four families (rows are kept by the `x` shifts). -/
theorem bodyEntries_forall {P : Entry → Prop}
    (hst : ∀ p b : Bool, ∀ e ∈ stationTable 0 p b, P e)
    (hseg : ∀ p east : Bool, ∀ e ∈ segTable 0 p east, P e)
    (hpre : ∀ p : Bool, ∀ e ∈ prefixTable 0 p, P e)
    (hhd : ∀ p : Bool, ∀ e ∈ headBody 0 p, P e) : ∀ e ∈ bodyEntries, P e := by
  have app : ∀ l₁ l₂ : List Entry, (∀ e ∈ l₁, P e) → (∀ e ∈ l₂, P e) → ∀ e ∈ l₁ ++ l₂, P e :=
    fun _ _ h₁ h₂ e he => (List.mem_append.mp he).elim (h₁ e) (h₂ e)
  unfold bodyEntries
  exact (app _ _ (app _ _ (app _ _ (app _ _ (app _ _
      (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (hst false false) (hst false true))
      (hseg false true)) (hseg false false)) (hpre false)) (hhd false)) (hst true false))
      (hst true true)) (hseg true true)) (hseg true false)) (hpre true)) (hhd true))

/-- Every body row is a template row (`Tile.Construction.Passes.Fup.TypedRows`: each entry is linked
to its template), so below `876`. -/
theorem bodyEntries_row_lt : ∀ e ∈ bodyEntries, e.row < 876 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_lt .even false e he
    · exact stationT_row_lt .even true e he
    · exact stationT_row_lt .odd false e he
    · exact stationT_row_lt .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_lt .even false e' he'
    · exact segT_row_lt .even true e' he'
    · exact segT_row_lt .odd false e' he'
    · exact segT_row_lt .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_lt .even e' he'
    · exact firstT_row_lt .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.dropLast_subset _ he)
    cases p
    · exact headT_row_lt .even e' he'
    · exact headT_row_lt .odd e' he'

/-- No body entry sits at a launch row (`432`, `875`: the head's last tile, the only template with
a launch label). -/
theorem bodyEntries_row_ne : ∀ e ∈ bodyEntries, e.row ≠ 432 ∧ e.row ≠ 875 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_ne .even false e he
    · exact stationT_row_ne .even true e he
    · exact stationT_row_ne .odd false e he
    · exact stationT_row_ne .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne .even false e' he'
    · exact segT_row_ne .even true e' he'
    · exact segT_row_ne .odd false e' he'
    · exact segT_row_ne .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne .even e' he'
    · exact firstT_row_ne .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := mem_dropLast_map (shiftX (-1)) (headRaw 0 p) he
    cases p
    · exact headT_dropLast_row_ne .even e' he'
    · exact headT_dropLast_row_ne .odd e' he'

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets
(`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing
(`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG rowShiftG_census)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

theorem oppI_idx : ∀ d : Direction 3, oppI (idx d) = idx d.opposite := by decide

theorem idx_four : ∀ d : Direction 3, idx d = 4 → d = zm := by decide

/-- **The receivers of a face are the generator bucket.** -/
theorem stockR_toList (s : ℕ) (d : Direction 3) : (stockR s d).toList = recvG s (idx d) := by
  rw [stockR_fcode, fcode_eq_codeG]
  unfold recvG
  by_cases h : codeG s (idx d) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    apply eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
    intro x
    rw [mem_bucket, mem_bucketG, fcode_eq_codeG, oppI_idx]

/-- `RowShiftG` on the face index is the stock's `RowShiftDir`. -/
theorem rowShiftDir_of_G (n r : ℕ) (d : Direction 3) (h : RowShiftG n r (idx d)) :
    RowShiftDir n r d := by
  unfold RowShiftDir
  apply Array.toList_inj.mp
  rw [Array.toList_map, stockR_toList, stockR_toList]
  exact h

/-- **The row condition of every pass-`0` face**, from the generator (`rowShiftG_census`): the
launch tile's `zm` face is the designed exception; the head's last `zp` face keeps its receivers
before the last pass. -/
theorem rowShift_censusG (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (d : Direction 3) : launchZmB r d = true ∨ RowShiftDir (876 * j) r d := by
  rcases rowShiftG_census j r hr hj (idx d) with ⟨h4, hr0⟩ | h
  · left
    have hd := idx_four d h4
    subst hd
    rcases hr0 with rfl | rfl <;> rfl
  · exact Or.inr (rowShiftDir_of_G _ _ _ h)

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.RouteShift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.TypedTables (stationT)

open Tile.Construction.Passes.Fup.TypedRows (headT_row_lt stationT_lu_cell segT_row_ne_lu firstT_row_ne_lu headT_row_ne_lu)

theorem shiftOK_of_rowShift {n : ℕ} {occupied : List Cell} {e : Entry}
    (hr : ∀ d, launchZmB e.row d = true ∨ RowShiftDir n e.row d)
    (hc : excCoveredB occupied e = true) : ShiftOK n occupied e := by
  intro d
  rcases hr d with hz | h
  · simp only [launchZmB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hz
    obtain ⟨rfl, hl⟩ := hz
    left
    simp only [excCoveredB, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    rcases hc with ⟨h0, h1⟩ | hc
    · rcases hl with hl | hl
      · exact absurd hl h0
      · exact absurd hl h1
    · exact hc
  · exact Or.inr h

theorem shiftOK_body (j : Fin 9) {occupied : List Cell} {e : Entry} (he : e ∈ bodyEntries)
    (hc : excCoveredB occupied e = true) : ShiftOK (876 * j.val) occupied e := by
  have hr : e.row < 876 := bodyEntries_row_lt e he
  have hne := bodyEntries_row_ne e he
  exact shiftOK_of_rowShift
    (Tile.Construction.Passes.Fup.StockG.rowShift_censusG j.val e.row hr
        (Or.inr ⟨by omega, hne.1, hne.2⟩)) hc

/-- Off the LU rows `0`, `433` an entry is covered. -/
theorem excCovered_of_row (occupied : List Cell) {e : Entry} (h0 : e.row ≠ 0) (h433 : e.row ≠ 433) :
    excCoveredB occupied e = true := by
  have a : (e.row != 0) = true := bne_iff_ne.mpr h0
  have b : (e.row != 433) = true := bne_iff_ne.mpr h433
  show ((e.row != 0 && e.row != 433) || decide (cellNbr e.cell zm ∈ occupied)) = true
  rw [a, b]
  rfl

/-- An entry whose `zm` neighbour is a blocker is covered. -/
theorem excCovered_of_nbr {occupied : List Cell} {e : Entry} (h : cellNbr e.cell zm ∈ occupied) :
    excCoveredB occupied e = true := by
  unfold excCoveredB
  rw [decide_eq_true h, Bool.or_true]

/-- A route entry (no LU row) is covered by any blockers. -/
theorem excCovered_route (occupied : List Cell) {l : List Entry}
    (h : ∀ e ∈ l, e.row ≠ 0 ∧ e.row ≠ 433) : l.all (excCoveredB occupied) = true :=
  List.all_eq_true.mpr fun e he => excCovered_of_row occupied (h e he).1 (h e he).2

/-- A station entry at an LU row is the launch `(-1,1,1)`, whose `zm` neighbour `(-1,1,0)` is a
station blocker. -/
theorem excCovered_station (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b final : Bool) :
    (stationT q b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
          true := by
  refine List.all_eq_true.mpr fun (e : Entry) he => ?_
  by_cases hr : e.row = 0 ∨ e.row = 433
  · obtain ⟨h1, h2, h3⟩ := stationT_lu_cell q b e he hr
    apply excCovered_of_nbr
    have hc : e.cell = ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
      show (e.1, e.2.1, e.2.2.1) = _
      rw [h1, h2, h3]
    have hz : cellNbr ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) zm = ((-1 : ℤ), (1 : ℤ), (0 : ℤ)) := by
      first | rfl | decide
    rw [hc, hz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))
  · exact excCovered_of_row _ (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))

theorem covered_fast :
    (∀ p b final : Bool, (stationTable 0 p b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
        true) ∧
    (∀ p east final : Bool, (segTable 0 p east).all
      (excCoveredB [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (prefixTable 0 p).all
      (excCoveredB [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (headTable 0 p).all (excCoveredB [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) =
      true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p b final
    cases p <;> cases b
    · exact excCovered_station .even false final
    · exact excCovered_station .even true final
    · exact excCovered_station .odd false final
    · exact excCovered_station .odd true final
  · intro p east final
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne_lu .even false e' he'
    · exact segT_row_ne_lu .even true e' he'
    · exact segT_row_ne_lu .odd false e' he'
    · exact segT_row_ne_lu .odd true e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne_lu .even e' he'
    · exact firstT_row_ne_lu .odd e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact headT_row_ne_lu .even e' he'
    · exact headT_row_ne_lu .odd e' he'

theorem shiftOK_prefix (j : Fin 9) (p : Bool) :
    ∀ e ∈ prefixTable 0 p, ShiftOK (876 * j.val)
      [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.2.2.1 p) e he)
  cases p <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.IdentityWalk
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityWalk

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Lift.Lift1J (Parity dirF searchDir stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (dirR TR LoR WR HR)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.TemplateTables (FLab Pl pl shP par stationP prefixP segP headP exitOf stepT walkT stationRt segRt prefixRt stationWalkB segWalkB prefixWalkB headWalkB dirFL idS)

open Tile.Construction.Passes.Fup.IdentityTiles (stationLab routeLab stL_eq rtL_eq IdState routeLab_state written_idS)

theorem dirFL_eq (γ : FLab) (h : IdState γ) : dirFL γ = idDir γ := by
  cases γ with
  | inl g =>
    cases g with
    | rdr _ _ l => exact Eq.refl (dirF l)
    | prv p s b l =>
      have hs : s = idS := h
      subst hs
      change searchDir p b (Tile.Construction.Passes.Lift.Lft1Control.written idS b) l =
        searchDir p b b l
      rw [written_idS]
  | inr r => exact Eq.refl (dirR r)

theorem stepT_eq (a b : Pl) (d : Direction 3) (ha : IdTile a) : stepT a b d = idStep a b d := by
  unfold stepT idStep
  cases h : a.2 d with
  | none => exact Eq.refl false
  | some γ => simp only [dirFL_eq γ (ha d γ h)]

theorem walkT_eq : ∀ (occupied : List Cell) (L : List Pl), (∀ x ∈ L, IdTile x) →
    walkT occupied L = idWalk occupied L
  | _, [], _ => by simp only [walkT, idWalk]
  | _, [_], _ => by simp only [walkT, idWalk]
  | occupied, a :: b :: rest, h => by
      have ih := walkT_eq (a.1 :: occupied) (b :: rest)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hs := stepT_eq a b (cellDir a.1 b.1) (h a (List.mem_cons_self ..))
      simp only [walkT, idWalk, ih, hs]

theorem prefixP_eq (p : Parity) : prefixP p = idPrefixP p := by
  unfold prefixP idPrefixP
  rw [rtL_eq]

theorem segP_eq (p : Parity) (east : Bool) : segP p east = idSegP p east := by
  unfold segP idSegP
  rw [rtL_eq]

theorem allId_pl {α : Type} (dx : ℤ) (g : α → FLab) (hg : ∀ l, IdState (g l))
    (l : List (Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α)) :
    AllId (l.map (pl dx g)) := by
  intro x hx d γ h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  change (m.2 d).map g = some γ at h
  cases hm : m.2 d with
  | none =>
    rw [hm] at h
    cases h
  | some l' =>
    have h' : some (g l') = some γ := by
      rw [hm] at h
      exact h
    cases h'
    exact hg l'

theorem allId_shP (sx : ℤ) {L : List Pl} (h : AllId L) : AllId (L.map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem allId_append {L L' : List Pl} (h : AllId L) (h' : AllId L') : AllId (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem allId_exitOf {L : List Pl} (h : AllId L) (c : Cell) : AllId (exitOf L c) := by
  intro y hy
  cases L with
  | nil => cases hy
  | cons x L =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact h x (List.mem_cons_self ..)

theorem allId_prefixP (p : Parity) : AllId (idPrefixP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_segP (p : Parity) (east : Bool) : AllId (idSegP p east) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem prefixRt_eq (p : Bool) : prefixRt p = idPrefixRt p := by
  unfold prefixRt idPrefixRt
  simp only [prefixP_eq, segP_eq]

theorem allId_prefixRt (p : Bool) : AllId (idPrefixRt p) :=
  allId_append (allId_prefixP _) (allId_exitOf (allId_segP _ _) _)

/-- **The return prefix walk is the walk at the identity transition.** -/
theorem prefixWalkB_eq (p : Bool) : prefixWalkB p = idPrefixWalk p := by
  unfold prefixWalkB idPrefixWalk
  rw [prefixRt_eq]
  exact walkT_eq _ _ (allId_prefixRt p)

end Tile.Construction.Passes.Fup.IdentityWalk



end

-- source: Tile.Construction.Passes.Fup.ReturnCheckE
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckE

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

theorem idPrefixWalk_e : Tile.Construction.Passes.Fup.IdentityWalk.idPrefixWalk false =
    true := by
  decide +kernel

theorem prefixWalk_e : Tile.Construction.Passes.Fup.TemplateTables.prefixWalkB false =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.prefixWalkB_eq]
  exact idPrefixWalk_e

theorem prefix_e (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j false ++ [prefixExit j false]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j false)
    (Tile.Construction.Passes.Fup.TemplateTables.prefix_route0 false prefixWalk_e)

end Tile.Construction.Passes.Fup.ReturnCheckE



end

-- source: Tile.Construction.Passes.Fup.ReturnCheckO
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckO

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

theorem idPrefixWalk_o : Tile.Construction.Passes.Fup.IdentityWalk.idPrefixWalk true =
    true := by
  decide +kernel

theorem prefixWalk_o : Tile.Construction.Passes.Fup.TemplateTables.prefixWalkB true =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.prefixWalkB_eq]
  exact idPrefixWalk_o

theorem prefix_o (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j true ++ [prefixExit j true]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j true)
    (Tile.Construction.Passes.Fup.TemplateTables.prefix_route0 true prefixWalk_o)

end Tile.Construction.Passes.Fup.ReturnCheckO



end

-- source: Tile.Construction.Passes.Fup.All
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.All

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

/-- **The whole-inventory route check of every station**: every state, parity,
bit and finality, with blockers the read guard, the exit guard and the
launch parent. -/
theorem stationTable_route (j : Fin 9) (p b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j p b ++ [exitTable j p final]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.StationCheckE.route_e j b final
  · exact Tile.Construction.Passes.Fup.StationCheckO.route_o j b final

end Tile.Construction.Passes.Fup.All



end

-- source: Tile.Construction.Passes.Fup.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Route

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem prefix_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j p ++ [prefixExit j p]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.prefix_e j
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.prefix_o j

end Tile.Construction.Passes.Fup.Route



end

-- source: Tile.Construction.Passes.Fup.FanTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.TemplateTables (Pl ent par headP lastStepT stepPart handoffB)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases c0_le codeG codeG_shift codeG_decomp labG_pass nextLab_last stockRowsT_fan bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (recvG launch_face)

open Tile.Construction.Passes.Fup.G4Rows (luLab codeG_base tlab_occ enc0_lu_lt codeG_fan)

open Tile.Construction.Passes.Fup.G4Codec (enc0 enc0_spec)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx)

open Tile.Construction.Passes.Fup.StockG (fcode_eq_codeG)

open Tile.Construction.Passes.Fup.TypedTables (rowOf)

open Tile.Construction.Passes.Fup.G4Codec (parityBit)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Checker.FiniteSingletonTrace (directions mem_directions indexBucket)

/-- FAN's launch rows have a blank `xm` face. -/
theorem codeG_fanRow_xm (k : ℕ) (hk : k < 2) : codeG (7884 + k) 0 = 0 := by
  unfold codeG Tile.Construction.Passes.Fup.G4Rows.labG Tile.Construction.Passes.Fup.G4Rows.faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- Off the `zp` face a FUP row carries codes up to `7884` (a launch label sits on `zp` only). -/
theorem codeG_le_of_ne5 (s i : ℕ) (hs : s < 7884) (hi : i ≠ 5) : codeG s i ≤ 7884 := by
  have hm : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hle := c0_le (s % 876) i hm
  rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc', h⟩ | ⟨-, hl, -, -⟩
  · omega
  · rcases hc' with h8 | h8 <;> omega
  · exfalso
    rcases c0_cases (s % 876) i hm with ⟨-, h'⟩ | ⟨x, -, -, h', hxlt⟩ | ⟨p', k', hx, -⟩
    · omega
    · omega
    · exact hi (launch_face _ i hm _ hx rfl).1

/-- The computed receiver bucket of a direction is the generator's (`stockR_toList`'s argument). -/
theorem bucket_toList (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList = bucketG (idx e) u := by
  apply Tile.Construction.Passes.Fup.G4Rows.eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
  intro x
  rw [mem_bucket, mem_bucketG, fcode_eq_codeG]

/-- No `xm` face carries FAN's `ln 0` codes `7887`, `7888` (they sit on FAN's launch rows' `xp`). -/
theorem xm_bucket_fanLn (b : ℕ) (hb : b < 2) :
    indexBucket (directionRows xm) (7887 + b) = #[] := by
  apply Array.toList_inj.mp
  rw [bucket_toList]
  show bucketG 0 (7887 + b) = []
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  rw [mem_bucketG] at hs
  obtain ⟨hs, hc⟩ := hs
  by_cases hfan : 7884 ≤ s
  · have h := codeG_fanRow_xm (s - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h
    omega
  · have := codeG_le_of_ne5 s 0 (by omega) (by decide)
    omega

end Tile.Construction.Passes.Fup.FanTables



end

-- source: Tile.Construction.Passes.Fup.FanJForm
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanJForm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

section FUP

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.All (fupDriver)

theorem refFup_tileSet : refFup.tileSet = tileSet := by
  simp only [refFup, oneTileSystem]

theorem refFup_glue : refFup.glue = physics := rfl

theorem fupIndex_checkRef : portIndex.checkB refFup.tileSet = true := by
  rw [refFup_tileSet]; exact portIndex_check

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

end FUP

end Tile.Construction.Passes.Fup.FanJForm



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

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem check_tail {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) :
    rawRouteCheck (a.cell :: occ) (b :: rest) = true := by
  simp only [rawRouteCheck, Bool.and_eq_true] at h
  exact h.2

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem fupStationOrigin (p : Bool) {L c : ℕ} (hc : c < L) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver p) L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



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

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph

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

-- source: Tile.Construction.Native.DispDataPB
section

open Tile.Construction.Native.DispData (FTile CodeData)

set_option autoImplicit false

set_option quotPrecheck false

noncomputable section

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.DispDataPB

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fup.FanJForm (refFup)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

open Tile.Construction.Native.RotatedRef (FaceRel SpellFaithful faceMap)

open Tile.Construction.Passes.Fan.Core (Parity Bay)

open Tile.Construction.Passes.Fan.Driver (fanDriver)

open Tile.Construction.Passes.Fan.Station (stationFamily)

open Tile.Construction.Passes.Fan.Route (headPoints segmentPiece)

open Tile.Construction.Passes.Fan.StructuralRouteRoles (routeRoleFamily)

open Tile.Construction.Passes.Fan.HeadSegments (headPositionNat)

open Tile.Construction.Passes.Fan.HeadRanges (headMoveNat)

open Tile.Construction.Passes.Fan.HeadForkSteps (gatePosition)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute westMoveNat)

open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable {D : CodeData (code := code) (hcode := hcode)}

/-- The FUP schedule still needs source membership and shared-tile exclusion. -/
theorem fup_owned_of_ref {t : FTile} (ht : t ∈ refFup.tileSet)
    (hn : t ∉ Tile.Construction.Passes.Fup.Restrict.excludedTiles) : t ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  exact Finset.mem_sdiff.mpr ⟨ht, hn⟩

end Tile.Construction.Native.DispDataPB

end



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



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

-- source: Tile.Construction.Intake.MigratedCore
section

set_option autoImplicit false

namespace Tile.Construction.Intake.MigratedCore

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Family)

open Tile.Construction.Passes.Fup.FanJForm (refFup)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Platform.TileNumbering.platform Tile.Construction.Passes.Fup.FanJForm.refFup
      Tile.Construction.Passes.Fup.PieceGenerated.tileSet

theorem inventoryTileAt_of_lookup (i : Nat)
    (r : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (h : Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i]? = some r) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i = r.toPhysical := by
  unfold Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
      Tile.Construction.Passes.Fup.PieceGenerated.tileRowArray
  rw [List.getElem?_toArray, h]
  rfl

/-- FAN's two launch rows `7884 + k` of the encoded stock (no other row is read). -/
theorem tileRows_fan (k : Nat) (hk : k < 2) :
    Tile.Construction.Passes.Fup.PieceGenerated.tileRows[7884 + k]? =
      some (Tile.Construction.Passes.Fup.G4Rows.encodeRow
        ([Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even,
            Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd].getD k [])) := by
  have hlt : 7884 + k < Tile.Construction.Passes.Fup.G4Rows.stockRowsT.length := by
    rw [Tile.Construction.Passes.Fup.G4Rows.stockRowsT_length]
    omega
  change Tile.Construction.Passes.Fup.G4Rows.tileRowsG[7884 + k]? = _
  unfold Tile.Construction.Passes.Fup.G4Rows.tileRowsG
  rw [List.getElem?_map,
      List.getElem?_eq_getElem hlt, ← Tile.Construction.Passes.Fup.G4Rows.getD_of_lt _ [] _ hlt,
    Tile.Construction.Passes.Fup.G4Rows.stockRowsT_fan k] <;> rfl

/-- Only the two boundary rows are read, through FAN's typed launch rows. -/
theorem fupLaunchTile_row (p : Bool) :
    fupLaunchTile p =
      (if p then (⟨0, 7887, 0, 0, 7885, 0⟩ : Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
        else ⟨0, 7888, 0, 0, 7886, 0⟩).toPhysical := by
  cases p
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 1 (by decide)).trans (by decide)
  · change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
    apply inventoryTileAt_of_lookup
    exact (tileRows_fan 0 (by decide)).trans (by decide)

/-- Both boundary placeholders are exactly the removed reference rows. -/
theorem fupLaunchTile_excluded (p : Bool) :
    fupLaunchTile p ∈ Tile.Construction.Passes.Fup.Restrict.excludedTiles := by
  unfold Tile.Construction.Passes.Fup.Restrict.excludedTiles
  rw [Tile.Construction.Passes.Fup.Restrict.excludedRows_eq, List.mem_toFinset]
  cases p
  · have h : fupLaunchTile false =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .odd)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7885 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 1 (by omega))
    rw [h]
    exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  · have h : fupLaunchTile true =
        (Tile.Construction.Passes.Fup.G4Rows.encodeRow
            (Tile.Construction.Passes.Fup.TypedFamily.fanRowT .even)).toPhysical := by
      change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt 7884 = _
      exact inventoryTileAt_of_lookup _ _ (tileRows_fan 0 (by omega))
    rw [h]
    exact List.mem_map_of_mem List.mem_cons_self

theorem fupLaunchTile_ne : fupLaunchTile false ≠ fupLaunchTile true := by
  rw [fupLaunchTile_row, fupLaunchTile_row]
  intro h
  have hx := congrFun h Tile.Checker.TreeStock.xp
  revert hx
  decide +kernel

/-- The existing cardinality theorem and the two literal memberships identify
all excluded receivers without scanning the inventory. -/
theorem excludedTiles_eq_launch : Tile.Construction.Passes.Fup.Restrict.excludedTiles =
    {fupLaunchTile false, fupLaunchTile true} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fupLaunchTile_excluded false
    · have he := Finset.mem_singleton.mp ht
      subst t
      exact fupLaunchTile_excluded true
  · rw [Tile.Construction.Passes.Fup.Restrict.excludedTiles_card, Finset.card_pair fupLaunchTile_ne]

theorem take_not_mem_drop {α : Type} {x : α}
    (xs : List α) (k : Nat) (hn : xs.Nodup) (hx : x ∈ xs.take k) :
    x ∉ xs.drop k := by
  induction k generalizing xs with
  | zero => simp at hx
  | succ k ih =>
      cases xs with
      | nil => simp at hx
      | cons y ys =>
          have hnd := List.nodup_cons.mp hn
          simp only [List.take_succ_cons, List.mem_cons] at hx
          simp only [List.drop_succ_cons]
          rcases hx with rfl | hx
          · intro hd
            exact hnd.1 (List.Sublist.mem hd (List.drop_sublist k ys))
          · exact ih ys hnd.2 hx

/-- A numeric row in the genuine source prefix is owned. The proof uses the
already checked physical-row nodup theorem, not a new stock comparison. -/
theorem inventoryTileAt_owned (i : Nat) (hi : i < 7884) :
    Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have hil : i < Tile.Construction.Passes.Fup.PieceGenerated.tileRows.length := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length]
    change i < 7886
    omega
  have htake : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt i ∈
      (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).map
        Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_eq_get i hil]
    apply List.mem_map.mpr
    refine ⟨Tile.Construction.Passes.Fup.PieceGenerated.tileRows[i], ?_, rfl⟩
    have hk : i < (Tile.Construction.Passes.Fup.PieceGenerated.tileRows.take 7884).length := by
      simp only [List.length_take]
      omega
    have hm := List.getElem_mem hk
    simpa only [List.getElem_take] using hm
  rw [List.map_take] at htake
  have hn := Tile.Construction.Passes.Fup.RestrictPhysicalCore.physicalRows_nodup
    Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt_mem i (by
      change i < 7886
      omega)
  · intro he
    change _ ∈ ((Tile.Construction.Passes.Fup.PieceGenerated.tileRows.drop 7884).map
      Tile.Construction.Passes.Fup.PieceGenerated.TileRow.toPhysical).toFinset at he
    have hd := List.mem_toFinset.mp he
    rw [List.map_drop] at hd
    exact take_not_mem_drop _ 7884 hn htake hd

/-- Every station starts in the genuine FUP prefix, independently of its
bit. This supplies the initial membership needed by the route induction. -/
theorem fupFirst_owned (p : Bool) (j : Fin 9) (b : Bool) :
    ((Tile.Construction.Passes.Fup.All.fupDriver p).first j b).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  change Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
    (Tile.Construction.Passes.Fup.Tables.launchRow j p) ∈ _
  apply inventoryTileAt_owned
  fin_cases j <;> cases p <;> decide

/-- An internal tile of a checked route has two distinct receiver directions.
The backward receiver is the already placed predecessor, so the forward
singleton cannot point back into that occupied cell. -/
theorem route_middle_two_receiver_directions
    {L : Type} [DecidableEq L] (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position 3))
    (first middle last : Position 3 × PhysicalTile 3 L)
    (d e : Direction 3) (hfirst : first.2 ∈ S.tileSet)
    (hleft : LocalStepOK S index occupied ⟨first, d, middle⟩)
    (hright : LocalStepOK S index (insert first.1 occupied) ⟨middle, e, last⟩) :
    ∃ d' e', d' ≠ e' ∧ (incomingTiles S middle.2 d').Nonempty ∧
      (incomingTiles S middle.2 e').Nonempty := by
  have hmiddle : middle.2 ∈ incomingTiles S first.2 d := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hleft.2.2.1]
    exact Finset.mem_singleton_self _
  have hback : first.2 ∈ incomingTiles S middle.2 d.opposite := by
    apply mem_incomingTiles.mpr
    refine ⟨hfirst, ?_⟩
    rw [Direction.opposite_opposite, S.glue.interactionLaw.symmetric]
    exact (mem_incomingTiles.mp hmiddle).2
  have hforward : last.2 ∈ incomingTiles S middle.2 e := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hright.2.2.1]
    exact Finset.mem_singleton_self _
  refine ⟨d.opposite, e, ?_, ⟨first.2, hback⟩, ⟨last.2, hforward⟩⟩
  intro he
  have hpos : last.1 = first.1 := by
    rw [← hright.1, ← he, ← hleft.1, nbr_nbr_opposite]
  apply hright.2.1
  rw [hpos]
  exact Finset.mem_insert_self first.1 occupied

end

end Tile.Construction.Intake.MigratedCore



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

-- source: Tile.Construction.Passes.Fup.PieceOwned
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceOwned

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Intake.MigratedCore

open Tile.Construction.Passes.Fup.FanJForm (refFup refFup_glue fupIndex_checkRef)

noncomputable section

theorem bonus_xm_4537 : (portXmRows[7887]?).getD #[] = #[] :=
  Tile.Construction.Passes.Fup.FanTables.xm_bucket_fanLn 0 (by decide)

theorem bonus_xm_4556 : (portXmRows[7888]?).getD #[] = #[] :=
  Tile.Construction.Passes.Fup.FanTables.xm_bucket_fanLn 1 (by decide)

theorem launch_indices_empty (p : Bool) (d : Direction 3) (hd : d ≠ zm) :
    receiverIndices (fupLaunchTile p) d = #[] := by
  rcases d with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;> cases p <;>
    simp [receiverIndices, fupLaunchTile_row, TileRow.toPhysical,
      Tile.Construction.Passes.Fup.PieceGenerated.mk, decodePort, faceCode, directionRows,
      indexBucket, xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite,
      bonus_xm_4537, bonus_xm_4556] at hd ⊢

theorem launch_incoming_only_zm (p : Bool) (d : Direction 3)
    (h : (incomingTiles refFup (fupLaunchTile p) d).Nonempty) : d = zm := by
  by_contra hd
  rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,
    ← receivers_eq refFup refFup_glue, receivers_indices,
    launch_indices_empty p d hd] at h
  simpa using h

theorem checked_middle_owned (occ : List Cell) (a b c : Entry)
    (rest : List Entry)
        (ha : inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (hc : rawRouteCheck occ (a :: b :: c :: rest) = true) :
    inventoryTileAt b.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  have hr := rawRouteCheck_sound refFup refFup_glue _ _ hc
  change (∃ d, LocalStepOK refFup portIndex (occ.map cellPos).toFinset
      ⟨decodeEntry a,d,decodeEntry b⟩) ∧ _ at hr
  obtain ⟨⟨d,hd⟩,hr⟩ := hr
  obtain ⟨⟨e,he⟩,hr⟩ := hr
  have haRef : inventoryTileAt a.row ∈ refFup.tileSet := by
    rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at ha
    exact (Finset.mem_sdiff.mp ha).1
  have htwo := route_middle_two_receiver_directions refFup portIndex fupIndex_checkRef
    (occ.map cellPos).toFinset (decodeEntry a) (decodeEntry b) (decodeEntry c)
    d e haRef hd he
  have hbRef : inventoryTileAt b.row ∈ refFup.tileSet := by
    have hm : (decodeEntry b).2 ∈ incomingTiles refFup (decodeEntry a).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refFup portIndex fupIndex_checkRef,hd.2.2.1]
      exact Finset.mem_singleton_self _
    exact (mem_incomingTiles.mp hm).1
  apply Tile.Construction.Native.DispDataPB.fup_owned_of_ref hbRef
  rw [excludedTiles_eq_launch]
  intro hb
  have hbonus : ∃ p, inventoryTileAt b.row = fupLaunchTile p := by
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact ⟨false,hb⟩
    · exact ⟨true,Finset.mem_singleton.mp hb⟩
  obtain ⟨p,hp⟩ := hbonus
  obtain ⟨d',e',hne,hd',he'⟩ := htwo
  change (incomingTiles refFup (inventoryTileAt b.row) d').Nonempty at hd'
  change (incomingTiles refFup (inventoryTileAt b.row) e').Nonempty at he'
  rw [hp] at hd' he'
  exact hne ((launch_incoming_only_zm p d' hd').trans
    (launch_incoming_only_zm p e' he').symm)

/-- The appended successor supplies the final emitted entry's forward step;
it is not itself required to be owned or emitted. -/
theorem checked_table_owned (occ : List Cell) (tbl : List Entry) (ex : Entry)
    (hc : rawRouteCheck occ (tbl ++ [ex]) = true)
    (hf : ∀ a, tbl.head? = some a → inventoryTileAt a.row ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    ∀ a ∈ tbl, inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  induction tbl generalizing occ with
  | nil => simp
  | cons a rest ih =>
      have ha := hf a rfl
      cases rest with
      | nil => simpa using ha
      | cons b rest =>
          have hb : inventoryTileAt b.row ∈
              Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
            cases rest with
            | nil => exact checked_middle_owned occ a b ex [] ha hc
            | cons c rest => exact checked_middle_owned occ a b c (rest ++ [ex]) ha hc
          have ht := Tile.Construction.Passes.Fup.Links.check_tail hc
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ha
          · exact ih (a.cell :: occ) ht (by intro v hv; cases hv; exact hb) m hm

theorem resetRow_lt (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.Tables.resetRow j p < 7884 := by
  fin_cases j <;> cases p <;> decide

theorem station_owned (j : Fin 9) (p b : Bool) :
    ∀ a ∈ Tile.Construction.Passes.Fup.Tables.stationTable j p b,
      inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (Tile.Construction.Passes.Fup.All.stationTable_route j p b true)
  intro a ha
  have he := Option.some.inj ((Tile.Construction.Passes.Fup.Tables.stationTable_head j p
      b).symm.trans ha)
  cases he
  exact fupFirst_owned p j b

theorem prefix_owned (j : Fin 9) (p : Bool) :
    ∀ a ∈ Tile.Construction.Passes.Fup.RouteTables.prefixTable j p,
      inventoryTileAt a.row ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  apply checked_table_owned _ _ _ (Tile.Construction.Passes.Fup.Route.prefix_check j p)
  intro a ha
  have he := Option.some.inj ((Tile.Construction.Passes.Fup.RouteTables.prefixTable_head j
      p).symm.trans ha)
  cases he
  exact inventoryTileAt_owned _ (resetRow_lt j p)

end

end Tile.Construction.Passes.Fup.PieceOwned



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

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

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

/-- **A station label of CBP is not in the FUP namespace**, in any frame. -/
theorem station_not_hu (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l)
        (j : Fin 4) :
    ¬ HeadIn HU (Tile.Construction.Frames.Frozen.label j (spell d l)) := by
  have hlt := station_class_lt d i e l h
  unfold spell Tile.Construction.Frames.Frozen.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨r, hr⟩ := sideSpell_invalid d l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨t, rfl⟩ := template_pre l.1 l.2 hlt x hs
    obtain ⟨r, hr⟩ := sideSpell_bf d t
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e = zp → e = zp := by
  decide

/-- **A route label of CBP in the FUP namespace is the `fup` launch on `+z`.** -/
theorem route_hu (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s) (j : Fin 4)
    (hL : HeadIn HU (Tile.Construction.Frames.Frozen.label j s)) :
    e = zp ∧ ∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .fup := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    have he : e = zp := hpf
    refine ⟨he, parity, ?_⟩
    cases key with
    | fup => exact hl.symm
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
      exact not_headIn_of_sep (by decide) hL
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
      exact not_headIn_of_sep (by decide) hL
    | bterm =>
      exfalso
      have hl' : s = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact not_headIn_of_sep (by decide) hL

/-- **A CBP tile presents a FUP-namespace label only on `+z`, and only as the framed `kFUP.1`
route launch of its own side.** -/
theorem cbp_hu (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Inv.family (.cbp side)).stock) (e : Direction 3) (L : String)
    (h : t e = some L) (hL : HeadIn HU L) :
    e = zp ∧ ∃ parity, L = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e L h
  rcases hs with ⟨i', l, hl, rfl⟩ | hs
  · exact (station_not_hu side i' _ l hl _ hL).elim
  · obtain ⟨he, parity, rfl⟩ := route_hu side _ s hs _ hL
    exact ⟨symm_zp _ e he, parity, rfl⟩

end Tile.Construction.Passes.Cbp.FupFace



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

-- source: Tile.Construction.Passes.Fup.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Family.FNs (HU HA)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows tileSet)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Passes.Fup.PieceGenerated.tileRows

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (Tile.Construction.Passes.Fup.String.labelName
        s)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s)) := by
  simp only [fupTile, R, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply]

theorem R_symm_opposite : ∀ (s : Fin 4) (e : Direction 3),
    (R s).symm e.opposite = ((R s).symm e).opposite := by decide

theorem R_opposite : ∀ (s : Fin 4) (d : Direction 3), R s d.opposite = (R s d).opposite := by
  decide

theorem R_symm_zm : ∀ s : Fin 4, (R s).symm ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (Tile.Construction.Passes.Fup.String.family s).stock at hu
  rw [Tile.Construction.Passes.Fup.String.family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Passes.Fup.String.sourceFamily, Tile.Construction.Family.Family.stock_map,
    Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

theorem sideText_pos : ∀ s : Fin 4, 0 < (Tile.Construction.Passes.Fup.String.sideText
    s).toList.length := by decide

theorem sideText_head_inj : ∀ s s' : Fin 4,
    (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? =
        (Tile.Construction.Passes.Fup.String.sideText s').toList[0]? → s = s' := by
  decide

/-- Every FUP label is a ten-character head, the side digit, and a tail. -/
theorem labelName_split (s : Fin 4) (c : Fin 7888) :
    ∃ H r, Tile.Construction.Passes.Fup.String.labelName s c = H ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ r) ∧
      (H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") := by
  unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
      Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    Tile.Construction.Passes.Fup.String.fupPrefix
  split_ifs
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[e,e:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[o,o:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FUP", ":" ++ Tile.Construction.Passes.Fup.G4Spell.tailG c, by
      simp only [String.append_assoc],
      Or.inl rfl⟩

/-- Position 10 of a framed FUP label is the side digit. -/
theorem char10 (H r x : String) (hH : H.toList.length = 10) (s : Fin 4) :
    (H ++ (Tile.Construction.Passes.Fup.String.sideText s ++ r) ++ x).toList[10]? =
        (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? := by
  simp only [String.toList_append, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hH, Nat.sub_self,
    List.getElem?_append_left (sideText_pos s)]

theorem head_len {H : String} (h : H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") : H.toList.length = 10 := by
  rcases h with rfl | rfl <;> decide

/-- **Framed FUP labels determine side and label.** -/
theorem fupLabel_inj (s s' : Fin 4) (c c' : Fin 7888)
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s')
        (Tile.Construction.Passes.Fup.String.labelName s' c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c)) :
    s' = s ∧ c' = c := by
  obtain ⟨H, r, hHr, hH⟩ := labelName_split s c
  obtain ⟨H', r', hHr', hH'⟩ := labelName_split s' c'
  have hs : s' = s := by
    have h10 := congrArg (fun x : String => x.toList[10]?) h
    simp only [Tile.Construction.Frames.Frozen.label, hHr, hHr'] at h10
    rw [char10 _ _ _ (head_len hH'), char10 _ _ _ (head_len hH)] at h10
    exact sideText_head_inj _ _ h10
  subst hs
  exact ⟨rfl, Tile.Construction.Passes.Fup.String.labelName_injective s'
      (Tile.Construction.Frames.Frozen.label_injective _ h)⟩

theorem labelName_hu (s : Fin 4) (c : Fin 7888) (hc : ¬ (c.val = 7884 ∨ c.val = 7885))
    (j : Fin 4) : HeadIn HU (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FUP" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
    unfold Tile.Construction.Passes.Fup.String.labelName
        Tile.Construction.Passes.Fup.String.fupPrefix
    rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
    simp only [String.append_assoc]
  refine ⟨"c43-r1-FUP", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hl, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_ha (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885)
    (j : Fin 4) : HeadIn HA (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : ∃ r, Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FAN" ++ r := by
    unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
        Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rcases hc with h | h
    · rw [if_pos h]
      exact ⟨Tile.Construction.Passes.Fup.String.sideText s ++
          (":" ++ ("north[north17[base,lo[e,e:kFAN" ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]"))), by
            simp only [String.append_assoc]⟩
    · rw [if_neg (by omega), if_pos h]
      exact ⟨Tile.Construction.Passes.Fup.String.sideText s ++
          (":" ++ ("north[north17[base,lo[o,o:kFAN" ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]"))), by
            simp only [String.append_assoc]⟩
  obtain ⟨r, hr⟩ := hl
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hr, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_fan (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885) :
    Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanEven s ∨
        Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanOdd s := by
  unfold Tile.Construction.Passes.Fup.String.labelName
  rcases hc with h | h
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr (by rw [if_neg (by omega), if_pos h])

/-- The two CBP `kFUP.1` launches are the FUP labels `434` (even route) and `3` (odd). -/
theorem launch_eq : ∀ side : Fin 4,
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨434, by decide⟩ ∧
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side true .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨3, by decide⟩ := by
  decide

theorem cbpFrame_eq : ∀ s : Fin 4, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s =
    Tile.Construction.Passes.Fup.String.outerFrame s := by
  decide

/-- The masks of the two `kFUP.1` labels have the `+z` bit. -/
theorem mask_4578 : bit (maskOf 3) 5 = true := by decide +kernel

theorem mask_4613 : bit (maskOf 434) 5 = true := by decide +kernel

theorem idx_zm : idx ⟨2, .negative⟩ = 4 := by decide

theorem oppIdx_4 : oppIdx 4 = 5 := by decide

attribute [local irreducible] E N starInventory

/-- A FUP partner of a non-input face is a FUP row on its own input face. -/
theorem fup_partner (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (p : Direction 3) (hp : predOf k = some p) (d : Direction 3) (hdp : d ≠ p) (c : Fin 7888)
    (hd : rowTile k d = some c) (s' : Fin 4) (tile : PhysicalTile 3 String)
    (hs' : tile ∈ (r5Inventory.family (Fam.fup s')).stock)
    (hT : tile (R s d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c))) :
    ∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ (R s d).opposite = R s q := by
  obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
  rw [fupTile_apply] at hT
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hs, hcc⟩ := fupLabel_inj s s' c c' hxl
  subst s'
  subst c'
  rw [← R_opposite, Equiv.symm_apply_apply] at hc'
  have hq := child_input hc hk hk' hp hd hdp hc'
  exact ⟨k', d.opposite, hk', hq, rfl, (R_opposite s d).symm⟩

set_option linter.constructorNameAsVariable false in
/-- **Whole-U* contact of the FUP family** (conditional on the checker). -/
theorem fup_contact (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label =
              Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
              s) (Tile.Construction.Passes.Fup.String.fanEven s) ∨
            label =
                Tile.Construction.Frames.Frozen.label
                (Tile.Construction.Passes.Fup.String.outerFrame s)
                (Tile.Construction.Passes.Fup.String.fanOdd s)))) := by
  obtain ⟨p, hp, hmask⟩ := out_mask hc k hk
  refine ⟨p, hp, ?_⟩
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, R s d = e := ⟨(R s).symm e, Equiv.apply_symm_apply _ _⟩
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  have hX' := hX
  rw [fupTile_apply, Equiv.symm_apply_apply] at hX'
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hX'
  obtain ⟨c, hcd, rfl⟩ := Option.map_eq_some_iff.mp hx
  subst hxl
  by_cases hfan : c.val = 7884 ∨ c.val = 7885
  · rcases Tile.Construction.Family.FNs.fanNs_owner tile ht _ _ hT (labelName_ha s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · refine Or.inr (Or.inr ⟨s', _, hs', hX, hT, ?_⟩)
      rcases labelName_fan s c hfan with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  · rcases Tile.Construction.Family.FNs.fupNs_owner tile ht _ _ hT (labelName_hu s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · exfalso
      obtain ⟨hz, parity, hpar⟩ := Tile.Construction.Passes.Cbp.FupFace.cbp_hu s' tile hs' _ _ hT
        (labelName_hu s c hfan _)
      -- the CBP launch is the FUP label 3 or 434 of the same side
      have hc' : c.val = 3 ∨ c.val = 434 := by
        rw [cbpFrame_eq] at hpar
        cases parity with
        | false =>
          rw [(launch_eq s').1] at hpar
          exact Or.inr (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
        | true =>
          rw [(launch_eq s').2] at hpar
          exact Or.inl (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
      -- the row carries it on `-z`
      have hzm : d = ⟨2, .negative⟩ := by
        have h1 : R s d = ⟨2, .negative⟩ := by
          rw [← Direction.opposite_opposite (R s d), hz]
          rfl
        rw [← R_symm_zm s, ← h1, Equiv.symm_apply_apply]
      have hb := hmask d c (by rw [hcd]) hdp
      rw [hzm, idx_zm] at hb
      have hpf := pair_free hc c.val c.isLt 4 (by decide)
      rw [oppIdx_4] at hpf
      rcases hc' with h | h
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4578⟩
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4613⟩

/-- **Whole-U* contact of the FUP family.** For every side `s` and row `k < 7884`, a positive
bond of `fupTile s k` with a U* tile is its assigned input face, a FUP row of the same side on
that row's input face, or the FUP → FAN launch into a FAN tile carrying the launch label. -/
theorem fup_positive_contact (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label =
              Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
              s) (Tile.Construction.Passes.Fup.String.fanEven s) ∨
            label =
                Tile.Construction.Frames.Frozen.label
                (Tile.Construction.Passes.Fup.String.outerFrame s)
                (Tile.Construction.Passes.Fup.String.fanOdd s)))) :=
  fup_contact Tile.Construction.Passes.Fup.CheckRun.fupCheck_true s k hk tile e ht hpos

end Tile.Construction.Passes.Fup.Contact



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

-- source: Tile.Construction.Select.PhaseZeroReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover

namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

end

end Tile.Construction.Select.ReturnGuardGeometry

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem nativeFrame_place_injective (frame : NativeFrame) :
    Function.Injective frame.place :=
  (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)

end

end Tile.Construction.Select.PhaseZeroReturnCover



end

-- source: Tile.Construction.Passes.Fup.FanReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- Both source origins recurse with the literal station shift (-32,0,0).
No origin formula, finite table, or valid-column arithmetic is assumed. -/
theorem fup_driver_origin_eq (parity : Bool) (n : Nat) :
    (Tile.Construction.Passes.Fup.All.fupDriver parity).origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Fup.All.fupDriver parity).origin n) =
        Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

/-- The actual FUP station rebase is the unchanged strip's column origin. -/
theorem fup_stationOrigin_eq_columnOrigin (parity : Bool) (length column : Nat) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver parity) length column =
      columnOrigin length column := by
  simp only [columnOrigin, stationOrigin, fup_driver_origin_eq]

end

end Tile.Construction.Passes.Fup.FanReadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Fup.FanReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Fup.FanReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Fup.FanReadCover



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

-- source: Tile.Construction.Passes.Fup.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

/-- The two original FAN launch-label masks have only the north output
direction. This reads two mask leaves, without scanning source rows. -/
theorem fan_mask_direction (c : Nat) (hc : c = 7884 ∨ c = 7885)
    (d : Direction 3)
    (hd : Tile.Construction.Passes.Fup.Check.bit (Tile.Construction.Passes.Fup.Check.maskOf c)
      (Tile.Construction.Passes.Fup.Check.idx d) = true) : d = Tile.Checker.TreeStock.zp := by
  rcases hc with rfl | rfl <;>
    rcases d with ⟨axis, sign⟩ <;> fin_cases axis <;> cases sign <;>
    revert hd <;> decide +kernel

/-- A non-input FAN launch face of a genuine source row points north.
The direction follows from the checked original row mask. -/
theorem fan_face_direction (k : Nat) (hk : k < 7884)
    (p : Direction 3) (hp : Tile.Construction.Passes.Fup.Check.predOf k = some p)
    (d : Direction 3) (notInput : d ≠ p)
    (c : Label) (face : Tile.Construction.Passes.Fup.Check.rowTile k d = some c)
    (fan : c.val = 7884 ∨ c.val = 7885) : d = Tile.Checker.TreeStock.zp := by
  obtain ⟨p', hp', mask⟩ := Tile.Construction.Passes.Fup.Check.out_mask
    Tile.Construction.Passes.Fup.CheckRun.fupCheck_true k hk
  rw [hp] at hp'
  cases hp'
  exact fan_mask_direction c.val fan d (mask d c face notInput)

/-- The two original reference placeholders are genuine reference stock
receivers; neither belongs to the installed owned FUP source family. -/
theorem bonus_mem (p : Bool) : Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈ tileSet := by
  cases p
  · exact inventoryTileAt_mem 7885 (by decide)
  · exact inventoryTileAt_mem 7884 (by decide)

theorem bonus_not_owned (p : Bool) :
    Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∉
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  intro owned
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset] at owned
  exact (Finset.mem_sdiff.mp owned).2 (Tile.Construction.Intake.MigratedCore.fupLaunchTile_excluded
      p)

/-- An original FAN launch code has the corresponding reference bonus
receiver. This uses the two already checked boundary-row identities. -/
theorem fan_numeric_receiver (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile)
    (c : Label) (face : t Tile.Checker.TreeStock.zp = some c)
    (fan : c.val = 7884 ∨ c.val = 7885) :
    ∃ p, Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
      receivers t Tile.Checker.TreeStock.zp := by
  have candidate : ∃ p, Tile.Construction.Intake.MigratedCore.fupLaunchTile p
      Tile.Checker.TreeStock.zm = some c := by
    rcases fan with hc | hc
    · have he : c = (⟨7884, by decide⟩ : Label) := Fin.ext hc
      subst c
      exact ⟨true, by rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]; rfl⟩
    · have he : c = (⟨7885, by decide⟩ : Label) := Fin.ext hc
      subst c
      exact ⟨false, by rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]; rfl⟩
  obtain ⟨p, hp⟩ := candidate
  refine ⟨p, ?_⟩
  rw [receivers, face]
  change Tile.Construction.Intake.MigratedCore.fupLaunchTile p ∈
    portFiber (Tile.Checker.TreeStock.zm, some c)
  rw [← portIndex_lookup,
    PortIndex.mem_lookup_iff _ tileSet portIndex_check]
  exact ⟨bonus_mem p, hp⟩

/-- A FAN contact at an internal checked step can only point at one of
that step's actual blocker cells: it cannot be its owned FUP successor.
The row masks, reference receiver fibre and owned-next proof together
exclude the boundary placeholder without assuming a FAN classifier. -/
theorem internal_fan_blocked
    (occupied : Finset (Position 3)) (current next : Position 3 ×
      Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex occupied
      ⟨current, out, next⟩)
    (ownedNext : next.2 ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (k : Nat) (hk : k < 7884) (currentRow : current.2 =
        Tile.Construction.Passes.Fup.Check.rowTile k)
    (p : Direction 3) (hp : Tile.Construction.Passes.Fup.Check.predOf k = some p)
    (d : Direction 3) (notInput : d ≠ p) (c : Label)
    (face : current.2 d = some c) (fan : c.val = 7884 ∨ c.val = 7885) :
    nbr current.1 d ∈ occupied := by
  have north := fan_face_direction k hk p hp d notInput c (currentRow ▸ face) fan
  obtain ⟨bonus, receives⟩ := fan_numeric_receiver current.2 c (north ▸ face) fan
  have incoming : Tile.Construction.Intake.MigratedCore.fupLaunchTile bonus ∈
      indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2 d := by
    rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue, north]
    exact receives
  by_cases forward : d = out
  · rw [forward, step.2.2.1] at incoming
    have eq := Finset.mem_singleton.mp incoming
    exact False.elim (bonus_not_owned bonus (eq ▸ ownedNext))
  · rcases step.2.2.2 d forward with blocked | empty
    · exact blocked
    · rw [empty] at incoming
      simpa using incoming

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Earlier registered blockers are occupied in the genuine finite past,
also when the current occurrence is itself below the tower's upper bound. -/
theorem registered_fresh (T : Tower raw N) (a b : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank b) :
    (history.placement b).position ∉ (T.1 a ha).source.Blk := by
  intro member
  obtain ⟨past⟩ := history.finitePast_nonempty b
  have occupied := Tile.Construction.Tower.BlockedOccupied.blk_occupied T a b ha earlier past
    (history.placement b).position member
  exact occupied (Tile.Construction.Invariant.ParentPresent.past_canAttach b past).2.1

theorem row_stock (k : Nat) (hk : k < 7884) : Tile.Construction.Passes.Fup.Check.rowTile k ∈
    tileSet := by
  have bound : k < tileRows.length := by rw [tileRows_length]; change k < 7886; omega
  unfold Tile.Construction.Passes.Fup.Check.rowTile
  rw [Tile.Construction.Passes.Fup.Contact.nth_eq tileRows k
      Tile.Construction.Passes.Fup.Check.blank bound]
  change (tileRows[k]).toPhysical ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem bound, rfl⟩)

/-- Same-side full physical contact transports back to the original
numeric reference receiver fibre. No tile is reconstructed from a label. -/
theorem numeric_contact (side : Fin 4) (k k' : Nat) (hk' : k' < 7884)
    (e : Direction 3)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fup.Contact.fupTile side k)
          (Tile.Construction.Passes.Fup.Contact.fupTile side k') e) :
    Tile.Construction.Passes.Fup.Check.rowTile k' ∈ receivers
        (Tile.Construction.Passes.Fup.Check.rowTile k)
      ((Tile.Construction.Passes.Fup.Contact.R side).symm e) := by
  obtain ⟨label, ha, hb⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at ha hb
  obtain ⟨name, hn, hlabel⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨c, hc, hcname⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨name', hn', hlabel'⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨c', hc', hcname'⟩ := Option.map_eq_some_iff.mp hn'
  have names : Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Fup.String.outerFrame side)
      (Tile.Construction.Passes.Fup.String.labelName side c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side c) := by
    rw [hcname', hlabel', hcname, hlabel]
  have same : c' = c := (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side c c' names).2
  subst c'
  rw [Tile.Construction.Passes.Fup.Contact.R_symm_opposite] at hc'
  rw [receivers, hc]
  change Tile.Construction.Passes.Fup.Check.rowTile k' ∈ portFiber
    (((Tile.Construction.Passes.Fup.Contact.R side).symm e).opposite, some c)
  rw [← portIndex_lookup, PortIndex.mem_lookup_iff _ tileSet portIndex_check]
  exact ⟨row_stock k' hk', hc'⟩

theorem fan_label_code (side : Fin 4) (c : Label)
    (label : String)
    (name : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
        side) (Tile.Construction.Passes.Fup.String.labelName side c) = label)
    (fan : label = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Fup.String.outerFrame side)
        (Tile.Construction.Passes.Fup.String.fanEven side) ∨
      label = Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          side) (Tile.Construction.Passes.Fup.String.fanOdd side)) :
    c.val = 7884 ∨ c.val = 7885 := by
  rcases fan with even | odd
  · have h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
      side) (Tile.Construction.Passes.Fup.String.labelName side c) =
        Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side (⟨7884, by decide⟩ : Label)) :=
              name.trans even
    exact Or.inl (congrArg Fin.val (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _
        h).2)
  · have h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
      side) (Tile.Construction.Passes.Fup.String.labelName side c) =
        Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.labelName side (⟨7885, by decide⟩ : Label)) :=
              name.trans odd
    exact Or.inr (congrArg Fin.val (Tile.Construction.Passes.Fup.Contact.fupLabel_inj side side _ _
        h).2)

/-- The original reference step resolves an actual whole-U* contact into
its exact full-tile successor or one of its original blocked cells. -/
theorem checked_contact (side : Fin 4) (k : Nat) (hk : k < 7884)
    (input : Direction 3) (assigned : Tile.Construction.Passes.Fup.Check.predOf k = some input)
    (occupied : Finset (Position 3)) (current next : Position 3 ×
      Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) (out : Direction 3)
    (row : current.2 = Tile.Construction.Passes.Fup.Check.rowTile k)
    (step : LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex occupied
        ⟨current,out,next⟩)
    (ownedNext : next.2 ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Fup.Contact.fupTile side k) u e)
    (notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R side input) :
    (e = Tile.Construction.Passes.Fup.Contact.R side out ∧ u = Dispatch.fupTile side next.2) ∨
      nbr current.1 ((Tile.Construction.Passes.Fup.Contact.R side).symm e) ∈ occupied := by
  let d := (Tile.Construction.Passes.Fup.Contact.R side).symm e
  have de : Tile.Construction.Passes.Fup.Contact.R side d = e := Equiv.apply_symm_apply _ _
  have dne : d ≠ input := by intro h; exact notInput (de.symm.trans (congrArg _ h))
  rcases Tile.Construction.Passes.Fup.Contact.fup_positive_contact side k hk u e stock positive with
    ⟨p, hp, contact⟩
  rw [assigned] at hp
  cases hp
  rcases contact with incoming | ⟨k', q, hk', hq, tile, direction⟩ |
    ⟨fanSide, label, fanStock, parentFace, childFace, launch⟩
  · exact False.elim (notInput incoming.1)
  · have hpos := positive
    rw [tile] at hpos
    have receives := numeric_contact side k k' hk' e hpos
    have member : Tile.Construction.Passes.Fup.Check.rowTile k' ∈
        indexedIncoming Tile.Construction.Passes.Fup.FanJForm.refFup portIndex current.2 d := by
      rw [← receivers_eq _ Tile.Construction.Passes.Fup.FanJForm.refFup_glue, row]
      exact receives
    by_cases forward : d = out
    · rw [forward, step.2.2.1] at member
      have nextRow := Finset.mem_singleton.mp member
      exact Or.inl ⟨de.symm.trans (congrArg _ forward),
        tile.trans (congrArg (Dispatch.fupTile side) nextRow)⟩
    · rcases step.2.2.2 d forward with blocked | empty
      · exact Or.inr blocked
      · rw [empty] at member
        simpa using member
  · rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at parentFace
    obtain ⟨name, hn, hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    obtain ⟨c, hc, hname⟩ := Option.map_eq_some_iff.mp hn
    have fanCode := fan_label_code side c label (by rw [hname, hlabel]) launch
    apply Or.inr
    exact internal_fan_blocked occupied current next out step ownedNext k hk row
      input assigned d dne c (row.symm ▸ hc) fanCode

/-- Extract one original checked step while retaining where every
occupied cell came from: fixed blockers or the actual earlier prefix. -/
theorem checked_step : ∀ (i : Nat) (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = true →
    (bound : i+1 < route.length) →
    ∃ (past : Finset (Position 3)) (out : Direction 3),
      LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex past
        ⟨decodeEntry (route[i]'(by omega)), out, decodeEntry (route[i+1]'bound)⟩ ∧
      ∀ q ∈ past, q ∈ occupied.map cellPos ∨
        q ∈ ((route.take i).map fun e => cellPos e.cell)
  | 0, occupied, a :: b :: rest, checked, bound => by
      have sound := rawRouteCheck_sound Tile.Construction.Passes.Fup.FanJForm.refFup
        Tile.Construction.Passes.Fup.FanJForm.refFup_glue _ _ checked
      obtain ⟨⟨out, step⟩, tail⟩ := sound
      refine ⟨_, out, step, ?_⟩
      intro q member
      exact Or.inl (List.mem_toFinset.mp member)
  | i+1, occupied, a :: b :: rest, checked, bound => by
      have tail := Tile.Construction.Passes.Fup.Links.check_tail checked
      obtain ⟨past, out, step, origin⟩ := checked_step i (a.cell :: occupied) (b :: rest)
        tail (by simp only [List.length_cons] at bound ⊢; omega)
      refine ⟨past, out, step, ?_⟩
      intro q member
      rcases origin q member with base | earlier
      · rcases List.mem_cons.mp base with equal | base
        · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
        · exact Or.inl base
      · exact Or.inr (List.mem_cons_of_mem _ earlier)
  | _, occupied, [], checked, bound => by simp at bound
  | _, occupied, [a], checked, bound => by
                                          simp only [List.length_cons, List.length_nil]
                                              at bound; omega

/-- The original entry of any already registered FUP piece occurs no
later than its current atom. Only earlier raw parents are traversed. -/
theorem piece_zero (T : Tower raw N) :
    ∀ (k : Nat) (a : history.NonseedOccurrence) (ha : history.rank a < N),
      history.rank a = k → ∀ (r : Dispatch.Occurrence),
      (T.1 a ha).source = .dispatch r →
      ∀ root, FupSource root r.source →
      ∃ (b : history.NonseedOccurrence) (hb : history.rank b < N)
        (w : Dispatch.Occurrence), history.rank b ≤ history.rank a ∧
        (T.1 b hb).source = .dispatch w ∧ w.source = r.source ∧ w.index.val = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha rank r registered root source
    by_cases zero : r.index.val = 0
    · exact ⟨a, ha, r, le_rfl, registered, rfl, zero⟩
    obtain ⟨-, ⟨-, initial, birth⟩, -, -⟩ := T.2 a ha
    cases href : (raw.parent a).atom.ref with
    | seed x =>
      have impossible := initial x href
      rw [registered] at impossible
      exact impossible.elim
    | birth m =>
      obtain ⟨b, hb, hm, edge⟩ := birth m href
      have hbN := lt_trans hb ha
      change AuthSourceEdge (.birth (history.rank a)) (T.1 b hbN).source (T.1 a ha).source at edge
      rw [registered] at edge
      generalize old : (T.1 b hbN).source = previous at edge
      cases edge with
      | selectDispatch before choice after root' phase column trace oldPiece body last
          word sender job version anchor side parity frame first columnZero indexZero pending =>
        rw [oldPiece] at source
        cases source
      | dispatch before after successor =>
        rcases successor.graph with ⟨same, index, choice⟩ | ⟨index, refine, choice⟩ |
          ⟨join, last, first, choice⟩ | ⟨branch⟩
        · obtain ⟨c, hc, w, hle, hw, hs, hz⟩ :=
            ih (history.rank b) (rank ▸ hb) b hbN rfl before old root (same ▸ source)
          exact ⟨c, hc, w, le_trans hle (Nat.le_of_lt hb), hw, hs.trans same, hz⟩
        · unfold Dispatch.PendingRefinement at refine
          split at refine
          next oldRoot ph col tr newRoot ph' col' tr' oldSource childSource =>
            rw [childSource] at source
            cases source
          · exact refine.elim
        · exact False.elim (zero first)
        · unfold Dispatch.FanBranch at branch
          split at branch
          next oldRoot live newRoot live' bay oldSource childSource =>
            rw [childSource] at source
            cases source
          · exact branch.elim

/-- The source's entry-parent cell is in the genuine strict past even
when the current index is interior to that piece. -/
theorem producer_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (source : FupSource root r.source) :
    r.frame.place r.source.producer ≠ (history.placement c).position := by
  obtain ⟨b, hb, w, hle, hw, hs, hz⟩ := piece_zero T _ a ha rfl r registered root source
  have fresh := registered_fresh T b c hb (lt_of_le_of_lt hle earlier)
  rw [hw] at fresh
  intro position
  apply fresh
  have parent : w.predecessorPosition = r.frame.place r.source.producer := by
    unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
    rw [dif_pos hz]
    change w.source.frame.place w.source.producer = r.source.frame.place r.source.producer
    rw [hs]
  rw [← position, ← parent]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
      (AuthSource.dispatch w : AuthSource code hcode hseed)

theorem render_injective (side : Fin 4) : Function.Injective (Dispatch.fupTile side) := by
  intro a b equal
  exact GlueLift.liftTile_injective (Tile.Construction.Passes.Fup.String.labelName side)
      (Tile.Construction.Passes.Fup.String.labelName_injective side)
    (Tile.Construction.Frames.Frozen.tile_injective (Tile.Construction.Passes.Fup.String.outerFrame
        side) equal)

theorem translate_nbr (offset x : Position 3) (d : Direction 3) :
    nbr (Position.translate offset x) d = Position.translate offset (nbr x d) := by
  funext axis
  simp only [nbr,Position.translate_apply]
  abel

end

end Tile.Construction.Passes.Fup.Registration



end

-- source: Tile.Construction.Passes.Fup.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StationRegistration.Route

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2}

/-- The two original station exit cells have exactly these common neighbours.
Only the six lattice directions are split; source parameters stay symbolic. -/
theorem station_exit_neighbours (q : Cell) (dn dr : Direction 3)
    (hn : nbr (cellPos q) dn = cellPos ((31 : ℤ), (1 : ℤ), (1 : ℤ)))
    (hr : nbr (cellPos q) dr = cellPos ((31 : ℤ), (2 : ℤ), (0 : ℤ))) :
    q = ((31 : ℤ), (1 : ℤ), (0 : ℤ)) ∨
      q = ((31 : ℤ), (2 : ℤ), (1 : ℤ)) := by
  have hn0 := congrFun hn (0 : Fin 3)
  have hn1 := congrFun hn (1 : Fin 3)
  have hn2 := congrFun hn (2 : Fin 3)
  have hr0 := congrFun hr (0 : Fin 3)
  have hr1 := congrFun hr (1 : Fin 3)
  have hr2 := congrFun hr (2 : Fin 3)
  rcases q with ⟨x,y,z⟩
  rcases dn with ⟨an,sn⟩
  rcases dr with ⟨ar,sr⟩
  fin_cases an <;> cases sn <;> fin_cases ar <;> cases sr <;>
    simp [nbr, Position.translate_apply, Direction.step, AxisSign.coefficient,
      cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos, Prod.mk.injEq] at * <;> omega

/-- Last-entry position is derived from both original checked routes and
the checked station hi-face predicate. Membership of a fork alone is not
used as a last-entry assertion. -/
theorem station_terminal_cell {code : CanonicalTargetCode 2} (j : Fin 9) (p b : Bool)
    (i : Nat) (hi : i < (Tile.Construction.Passes.Fup.Tables.stationTable j p b).length)
    (last : i+1 = (Tile.Construction.Passes.Fup.Tables.stationTable j p b).length) :
    ((Tile.Construction.Passes.Fup.Tables.stationTable j p b)[i]'hi).cell =
      ((31 : ℤ), (1 : ℤ), (0 : ℤ)) := by
  let es := Tile.Construction.Passes.Fup.Tables.stationTable j p b
  change i < es.length at hi
  change i+1 = es.length at last
  have hn : i+1 < (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hr : i+1 < (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  obtain ⟨pastN,dn,stepN,_⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      [Tile.Construction.Passes.Fup.Fup.readGuardCell b,
          Tile.Construction.Passes.Fup.Fup.exitGuardCell false, (-1,1,0)]
      (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false])
      (Tile.Construction.Passes.Fup.All.stationTable_route j p b false) hn
  obtain ⟨pastR,dr,stepR,_⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      [Tile.Construction.Passes.Fup.Fup.readGuardCell b,
          Tile.Construction.Passes.Fup.Fup.exitGuardCell true, (-1,1,0)]
      (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true])
      (Tile.Construction.Passes.Fup.All.stationTable_route j p b true) hr
  have endN : (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p false])[i+1]'hn =
      Tile.Construction.Passes.Fup.Tables.exitTable j p false := by
    rw [List.getElem_append_right (by omega)]
    simp [last, es]
  have endR : (es ++ [Tile.Construction.Passes.Fup.Tables.exitTable j p true])[i+1]'hr =
      Tile.Construction.Passes.Fup.Tables.exitTable j p true := by
    rw [List.getElem_append_right (by omega)]
    simp [last, es]
  rw [List.getElem_append_left hi, endN] at stepN
  rw [List.getElem_append_left hi, endR] at stepR
  have adjN : nbr (cellPos (es[i]'hi).cell) dn = cellPos ((31 : ℤ),1,1) := stepN.1
  have adjR : nbr (cellPos (es[i]'hi).cell) dr = cellPos ((31 : ℤ),2,0) := stepR.1
  rcases station_exit_neighbours _ dn dr adjN adjR with fork | bad
  · exact fork
  · have hiFace := Tile.Construction.Passes.Fup.Tables.stationTable_hi_face j p b
      (es[i]'hi) (List.getElem_mem hi) (by rw [bad])
    rw [bad] at hiFace
    norm_num at hiFace

theorem head_mem {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) : a ∈ l := by
  cases l <;> simp_all

/-- Both appended exit tiles are owned by original source pieces. The
nonfinal exit is a station head; the final exit is a reset-prefix head. -/
theorem station_exit_owned (j : Fin 9) (p final : Bool) :
    (decodeEntry (Tile.Construction.Passes.Fup.Tables.exitTable j p final)).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  cases final
  · have head := Tile.Construction.Passes.Fup.Tables.stationTable_head j p false
    have member : ((-1 : ℤ),1,1,Tile.Construction.Passes.Fup.Tables.launchRow j p) ∈
        Tile.Construction.Passes.Fup.Tables.stationTable j p false := by
      exact head_mem head
    simpa only [Tile.Construction.Passes.Fup.Tables.exitTable,Bool.false_eq_true,if_false,
        decodeEntry,Entry.row] using
      Tile.Construction.Passes.Fup.PieceOwned.station_owned j p false _ member
  · have head := Tile.Construction.Passes.Fup.RouteTables.prefixTable_head j p
    have member : ((31 : ℤ),2,0,Tile.Construction.Passes.Fup.Tables.resetRow j p) ∈
        Tile.Construction.Passes.Fup.RouteTables.prefixTable j p := by
      exact head_mem head
    exact Tile.Construction.Passes.Fup.PieceOwned.prefix_owned j p _ member

theorem source_moves (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves =
      (entries root pass column).map (move root pass column) := by
  simp only [Dispatch.SourcePiece.moves, Dispatch.fupMoves, entries, move, offset,
    List.map_inj_left, implies_true]

theorem source_length (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves.length =
      (entries root pass column).length := by
  rw [source_moves, List.length_map]

theorem source_get (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (Dispatch.SourcePiece.fupStation root pass column).moves.length) :
    (Dispatch.SourcePiece.fupStation root pass column).moves[i]'hi =
      move root pass column ((entries root pass column)[i]'(by
        rwa [← source_length root pass column])) := by
  simp only [source_moves, List.getElem_map]

theorem offset_eq (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    offset root pass column = Tile.Checker.TreeStock.pos (32 * (column.val : ℤ)) 0 0 :=
  Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity pass) column.isLt

theorem route_bound (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    i+1 < (stationRoute root pass column).length := by
  simp only [stationRoute, List.length_append, List.length_singleton]
  omega

theorem route_check (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    rawRouteCheck (blockers root pass column) (stationRoute root pass column) = true :=
  Tile.Construction.Passes.Fup.All.stationTable_route pass (root.fupParity pass)
    ((root.fupWord pass).bits[column.val]'column.isLt) (finality root pass column)

theorem route_next_owned (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    (decodeEntry ((stationRoute root pass column)[i+1]'(route_bound root pass column i hi))).2 ∈
      Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  by_cases hn : i+1 < (entries root pass column).length
  · dsimp only [stationRoute]
    rw [List.getElem_append_left hn]
    exact Tile.Construction.Passes.Fup.PieceOwned.station_owned pass (root.fupParity pass)
      ((root.fupWord pass).bits[column.val]'column.isLt) _ (List.getElem_mem hn)
  · have last : i+1 = (entries root pass column).length := by omega
    dsimp only [stationRoute]
    rw [List.getElem_append_right (by omega)]
    have sub : i+1 - (entries root pass column).length = 0 := by omega
    simp only [sub, List.getElem_cons_zero]
    exact station_exit_owned pass (root.fupParity pass) (finality root pass column)

theorem route_step {code : CanonicalTargetCode 2} (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat)
    (hi : i < (entries root pass column).length) :
    ∃ (past : Finset (Position 3)) (out : Direction 3),
      LocalStepOK Tile.Construction.Passes.Fup.FanJForm.refFup portIndex past
        ⟨decodeEntry ((entries root pass column)[i]'hi), out,
         decodeEntry ((stationRoute root pass column)[i+1]'(route_bound root pass column i hi))⟩ ∧
      ∀ q ∈ past, q ∈ (blockers root pass column).map cellPos ∨
        q ∈ ((entries root pass column).take i).map (fun e => cellPos e.cell) := by
  obtain ⟨past,out,step,origin⟩ :=
    Tile.Construction.Passes.Fup.Registration.checked_step (code := code) i
      (blockers root pass column) (stationRoute root pass column)
      (route_check root pass column) (route_bound root pass column i hi)
  dsimp only [stationRoute] at step
  rw [List.getElem_append_left hi] at step
  refine ⟨past,out,step,?_⟩
  intro q hq
  rcases origin q hq with fixed | prior
  · exact Or.inl fixed
  · exact Or.inr (by
      simpa only [stationRoute, List.take_append_of_le_length (Nat.le_of_lt hi)] using prior)

theorem prior_map (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (i : Nat) (frame : NativeFrame) :
    ((Dispatch.SourcePiece.fupStation root pass column).moves.take i).map
        (fun m => frame.place m.1) =
      ((entries root pass column).take i).map
        (fun e => frame.place (Position.translate (offset root pass column) (cellPos e.cell))) := by
  rw [source_moves]
  simp only [← List.map_take, List.map_map, Function.comp_def]
  rfl

theorem length_pos_of_head {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) : 0 < l.length := by
  cases l <;> simp_all

theorem zero_of_head {α : Type} {l : List α} {a : α}
    (head : l.head? = some a) (h : 0 < l.length) : l[0]'h = a := by
  cases l <;> simp_all

theorem next_column_head (root : Dispatch.Root) (pass : Fin 9)
    (column next : Fin (root.fupWord pass).bits.length)
    (successor : next.val = column.val+1) :
    (Dispatch.SourcePiece.fupStation root pass next).moves.head? =
      some (move root pass column (exit root pass column)) := by
  have nonfinal : finality root pass column = false := by
    simp only [finality, decide_eq_false_iff_not]
    have := next.isLt
    omega
  rw [source_moves, List.head?_map]
  change Option.map (move root pass next)
      ((Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
        ((root.fupWord pass).bits[next.val]'next.isLt)).head?) = _
  rw [Tile.Construction.Passes.Fup.Tables.stationTable_head]
  simp only [Option.map_some]
  apply congrArg some
  rw [exit, nonfinal]
  simp only [Tile.Construction.Passes.Fup.Tables.exitTable,Bool.false_eq_true,if_false]
  apply Prod.ext
  · simp only [move, offset_eq, decodeEntry, Entry.cell]
    funext a
    fin_cases a <;>
      simp [cellPos, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
          Position.translate_apply,
        successor] <;> push_cast <;> ring
  · rfl

theorem next_column_producer (root : Dispatch.Root) (pass : Fin 9)
    (column next : Fin (root.fupWord pass).bits.length)
    (successor : next.val = column.val+1) :
    (Dispatch.SourcePiece.fupStation root pass next).producer =
      Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
  change Position.translate (offset root pass next) (Tile.Checker.TreeStock.pos (-1) 1 0) = _
  rw [offset_eq, offset_eq]
  funext a
  fin_cases a <;>
    simp [cellPos, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
        Position.translate_apply,
      successor] <;> push_cast <;> ring

theorem last_column_offset (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1) =
      offset root pass column := by
  have hc : (root.fupWord pass).bits.length-1 = column.val := by omega
  calc
    columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1) =
        columnOrigin (root.fupWord pass).bits.length column.val :=
      congrArg (columnOrigin (root.fupWord pass).bits.length) hc
    _ = offset root pass column :=
      (Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin
        (root.fupParity pass) (root.fupWord pass).bits.length column.val).symm

theorem reset_head (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupPrefix root pass).moves.head? =
      some (move root pass column (exit root pass column)) := by
  have final : finality root pass column = true := by simp [finality, last]
  change (Dispatch.fupMoves root.side _ _).head? = _
  rw [Dispatch.fupMoves, List.head?_map, Tile.Construction.Passes.Fup.RouteTables.prefixTable_head]
  rw [last_column_offset root pass column last]
  simp only [Option.map_some]
  simpa only [exit, final, Tile.Construction.Passes.Fup.Tables.exitTable, move,ite_true]

theorem reset_producer (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (last : column.val+1 = (root.fupWord pass).bits.length) :
    (Dispatch.SourcePiece.fupPrefix root pass).producer =
      Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
  change Position.translate (columnOrigin _ _) (Tile.Checker.TreeStock.pos 31 1 0) = _
  simpa only [last_column_offset root pass column last,cellPos,
    Tile.Construction.Passes.Fup.PieceGenerated.pos,Tile.Checker.TreeStock.pos]

/-- Original source continuation at every local ordinal. No geometry,
next tile, selected row, output, or caller classification is assumed.
The exact next numeric entry remains tied to the actual original word. -/
theorem station_next {code : CanonicalTargetCode 2} (r : Dispatch.Occurrence) (newRef : EntryRef)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    ∃ (after : Dispatch.Occurrence),
      after.ref = newRef ∧ after.parent = r.ref ∧ after.choice = none ∧
      Dispatch.SourceGraph r after ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = move root pass column
        ((stationRoute root pass column)[r.index.val+1]'(route_bound root pass column r.index.val
          (by simpa only [← source_length root pass column, ← source] using r.index.isLt))) := by
  let ordinal : Nat := r.index.val
  have hi : ordinal < (entries root pass column).length := by
    simpa only [← source_length root pass column, ← source] using r.index.isLt
  have oldMove : r.localMove =
      move root pass column ((entries root pass column)[ordinal]'hi) := by
    have bound : ordinal < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
      simpa only [source] using r.index.isLt
    simpa only [Dispatch.Occurrence.localMove,source] using
      source_get root pass column ordinal bound
  have oldNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached ordinal = false := by
      rw [source]
      rfl
    change r.choice.isSome = r.source.choiceReached ordinal at h
    rw [zero] at h
    cases choice : r.choice with
    | none => rfl
    | some ref => rw [choice] at h; cases h
  by_cases internal : ordinal+1 < (entries root pass column).length
  · have hn : ordinal+1 < r.source.moves.length := by
      rw [source, source_length]
      exact internal
    let after : Dispatch.Occurrence :=
      ⟨newRef,r.ref,r.source,⟨ordinal+1,hn⟩,none,by
        simp only [Option.isSome_none, source, Dispatch.SourcePiece.choiceReached]⟩
    refine ⟨after,rfl,rfl,rfl,?_,rfl,?_,?_⟩
    · apply Dispatch.SourceGraph.serial r after rfl rfl
      unfold Dispatch.ChoiceStep
      rw [oldNone]
      exact Or.inl rfl
    · change (if h : ordinal+1 = 0 then r.source.producer else
        (r.source.moves[ordinal+1-1]'(by omega)).1) = _
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl
    · have bound : ordinal+1 < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
        simpa only [source] using hn
      dsimp only [stationRoute]
      rw [List.getElem_append_left internal]
      simpa only [after,Dispatch.Occurrence.localMove,source] using
        source_get root pass column (ordinal+1) bound
  · have last : ordinal+1 = (entries root pass column).length := by omega
    have sourceLast : ordinal+1 = r.source.moves.length := by
      rw [source, source_length]
      exact last
    have oldCell := station_terminal_cell (code := code) pass (root.fupParity pass)
      ((root.fupWord pass).bits[column.val]'column.isLt) ordinal hi last
    change ((entries root pass column)[ordinal]'hi).cell = ((31 : Int),1,0) at oldCell
    have oldPosition : r.localMove.1 =
        Position.translate (offset root pass column) (cellPos ((31 : ℤ),1,0)) := by
      rw [oldMove]
      change Position.translate _ (cellPos _) = _
      rw [oldCell]
    have nextEntry : (stationRoute root pass column)[ordinal+1]'(route_bound root pass column _
        hi) =
        exit root pass column := by
      dsimp only [stationRoute]
      rw [List.getElem_append_right (by omega)]
      simp only [last, Nat.sub_self, List.getElem_cons_zero]
    by_cases lastColumn : column.val+1 = (root.fupWord pass).bits.length
    · let s : Dispatch.SourcePiece := .fupPrefix root pass
      have head : s.moves.head? = some (move root pass column (exit root pass column)) :=
        reset_head root pass column lastColumn
      have positive : 0 < s.moves.length := length_pos_of_head head
      let after : Dispatch.Occurrence :=
        ⟨newRef,r.ref,s,⟨0,positive⟩,none,rfl⟩
      refine ⟨after,rfl,rfl,rfl,?_,?_,?_,?_⟩
      · refine Dispatch.SourceGraph.join r after ?_ sourceLast rfl ?_
        · change Dispatch.PieceJoin r.source s
          rw [source]
          exact Dispatch.PieceJoin.fupReset root pass column lastColumn
        · simp only [Dispatch.JoinChoice, source, after, s]
      · change (root.fupFrame pass) = r.source.frame
        simp only [source, Dispatch.SourcePiece.frame]
      · change s.producer = r.localMove.1
        rw [oldPosition]
        exact reset_producer root pass column lastColumn
      · rw [nextEntry]
        exact zero_of_head head positive
    · have nextBound : column.val+1 < (root.fupWord pass).bits.length := by
        have := column.isLt
        omega
      let next : Fin (root.fupWord pass).bits.length := ⟨column.val+1,nextBound⟩
      let s : Dispatch.SourcePiece := .fupStation root pass next
      have head : s.moves.head? = some (move root pass column (exit root pass column)) :=
        next_column_head root pass column next rfl
      have positive : 0 < s.moves.length := length_pos_of_head head
      let after : Dispatch.Occurrence :=
        ⟨newRef,r.ref,s,⟨0,positive⟩,none,rfl⟩
      refine ⟨after,rfl,rfl,rfl,?_,?_,?_,?_⟩
      · refine Dispatch.SourceGraph.join r after ?_ sourceLast rfl ?_
        · change Dispatch.PieceJoin r.source s
          rw [source]
          exact Dispatch.PieceJoin.fupNext root pass column next rfl
        · simp only [Dispatch.JoinChoice, source, after, s]
      · change (root.fupFrame pass) = r.source.frame
        simp only [source, Dispatch.SourcePiece.frame]
      · change s.producer = r.localMove.1
        rw [oldPosition]
        exact next_column_producer root pass column next rfl
      · rw [nextEntry]
        exact zero_of_head head positive

end

end Tile.Construction.Passes.Fup.StationRegistration.Route

namespace Tile.Construction.Passes.Fup.StationRegistration.Material

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

theorem station_stage (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    stage (AuthSource.dispatch r : AuthSource code hcode hseed) =
      some (.dispatch root (.fup pass)) := by
  simp only [stage, source]

theorem station_need_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column)
    (need : Need)
    (member : need ∈ needs hcode hseed (.dispatch root (.fup pass))) :
    need.position ∈ (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  rw [station_stage root pass column r source]
  exact List.mem_map.mpr ⟨need, member, rfl⟩

theorem station_read_need (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (⟨.read column.val ((root.fupWord pass).bits.get column),
      (root.fupFrame pass).place
        (Position.translate (columnOrigin (root.fupWord pass).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord pass).bits.get
              column)))⟩ : Need) ∈
      needs hcode hseed (.dispatch root (.fup pass)) := by
  unfold needs strip
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨column, by simp, ?_⟩
  exact List.mem_cons.mpr (Or.inl rfl)

theorem station_exit_need (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) :
    (⟨.exit column.val (decide (column.val+1 = (root.fupWord pass).bits.length)),
      (root.fupFrame pass).place
        (Position.translate (columnOrigin (root.fupWord pass).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val+1 = (root.fupWord pass).bits.length))))⟩ : Need) ∈
      needs hcode hseed (.dispatch root (.fup pass)) := by
  unfold needs strip
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨column, by simp, ?_⟩
  exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))

theorem station_read_guard_eq (bit : Bool) :
    cellPos (Tile.Construction.Passes.Fup.Fup.readGuardCell bit) =
      Tile.Construction.Passes.Delay.Driver.readGuard bit := by
  cases bit <;> funext axis <;> fin_cases axis <;> rfl

theorem station_exit_guard_eq (final : Bool) :
    cellPos (Tile.Construction.Passes.Fup.Fup.exitGuardCell final) =
      Tile.Construction.Passes.Delay.Driver.exitGuard final := by
  cases final <;> funext axis <;> fin_cases axis <;> rfl

theorem station_read_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos (Tile.Construction.Passes.Fup.Fup.readGuardCell
          ((root.fupWord pass).bits[column.val]'column.isLt)))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  rw [Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin,
    station_read_guard_eq]
  simpa only [List.get_eq_getElem] using
    station_need_mem_Blk root pass column r source _
      (station_read_need root pass column)

theorem station_exit_mem_Blk (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (r : Dispatch.Occurrence)
    (source : r.source = .fupStation root pass column) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos (Tile.Construction.Passes.Fup.Fup.exitGuardCell
          (decide (column.val+1 = (root.fupWord pass).bits.length))))) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  rw [Tile.Construction.Passes.Fup.FanReadGeometry.fup_stationOrigin_eq_columnOrigin,
    station_exit_guard_eq]
  exact station_need_mem_Blk root pass column r source _
    (station_exit_need root pass column)

theorem station_blocker_not_birth (T : Tower raw N)
    (c a : history.NonseedOccurrence) (ha : history.rank a < N)
    (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column)
    (q : Cell)
    (member : q ∈
      [Tile.Construction.Passes.Fup.Fup.readGuardCell ((root.fupWord
          pass).bits[column.val]'column.isLt),
       Tile.Construction.Passes.Fup.Fup.exitGuardCell (decide
           (column.val+1 = (root.fupWord pass).bits.length)),
       ((-1 : Int),1,0)]) :
    (root.fupFrame pass).place
      (Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length column.val)
        (cellPos q)) ≠ (history.placement c).position := by
  have fresh := Tile.Construction.Passes.Fup.Registration.registered_fresh T a c ha earlier
  rw [registered] at fresh
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · intro equal
    apply fresh
    rw [← equal]
    exact station_read_mem_Blk root pass column r source
  · intro equal
    apply fresh
    rw [← equal]
    exact station_exit_mem_Blk root pass column r source
  · have hsource : Tile.Construction.Passes.Fup.Registration.FupSource root r.source :=
      source ▸ Tile.Construction.Passes.Fup.Registration.FupSource.station pass column
    have h := Tile.Construction.Passes.Fup.Registration.producer_not_birth
      T c a ha earlier r registered root hsource
    simpa only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame,
      Dispatch.SourcePiece.producer, cellPos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Checker.TreeStock.pos] using h

end

end Tile.Construction.Passes.Fup.StationRegistration.Material

namespace Tile.Construction.Passes.Fup.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.StationRegistration.Route

open Tile.Construction.Passes.Fup.StationRegistration.Material

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

/-- Recover the source input from an actual placed neighbor equality. -/
theorem inputFace_eq_of_placed_nbr (r : Dispatch.Occurrence)
    (e : Direction 3)
    (step : nbr r.position e = r.predecessorPosition) :
    r.inputFace = e := by
  obtain ⟨d, rfl⟩ := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).surjective e
  have localStep : nbr r.localMove.1 d = r.predecessorLocal := by
    apply Tile.Construction.Select.PhaseZeroReturnCover.nativeFrame_place_injective r.frame
    rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
    exact step
  change r.frame.direction
    (Tile.Construction.Select.Select.routeDirection r.localMove.1 r.predecessorLocal) =
      r.frame.direction d
  exact congrArg r.frame.direction
    (Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localStep)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

/-- Every original station ordinal determines the full actual next birth,
including next-column and final station-to-prefix joins. -/
theorem raw_fup_station_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧
      after.choice = none ∧
      ((history.placement c).position, (history.placement c).tile) =
        (after.position, after.tile) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  have fup : Tile.Construction.Passes.Fup.Registration.FupSource root r.source :=
    source ▸ Tile.Construction.Passes.Fup.Registration.FupSource.station pass column
  obtain ⟨k, hk, input, oldTile, assigned, inputBlocked⟩ :=
    Tile.Construction.Passes.Fup.Registration.registered_input T _ a haN rfl r reg root fup

  let e := (raw.parent c).direction.opposite
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    r.tile (history.placement c).tile e at positive
  have notInput : e ≠ Tile.Construction.Passes.Fup.Contact.R root.side input := by
    intro equal
    apply fresh
    rw [position, equal]
    exact inputBlocked

  have indexBound : r.index.val < (entries root pass column).length := by
    simpa only [← source_length root pass column, ← source] using r.index.isLt
  have sourceBound :
      r.index.val < (Dispatch.SourcePiece.fupStation root pass column).moves.length := by
    simpa only [← source] using r.index.isLt
  have oldLocal : r.localMove =
      move root pass column ((entries root pass column)[r.index.val]'indexBound) := by
    simpa only [Dispatch.Occurrence.localMove, source] using
      source_get root pass column r.index.val sourceBound

  obtain ⟨past, out, step, origin⟩ :=
    route_step (code := code) root pass column r.index.val indexBound
  have tile : r.tile = Dispatch.fupTile root.side
      (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).2 :=
    congrArg Prod.snd oldLocal
  have row : (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).2 =
      Tile.Construction.Passes.Fup.Check.rowTile k :=
    Tile.Construction.Passes.Fup.Registration.render_injective root.side (tile.symm.trans oldTile)
  have nativePositive := positive
  rw [oldTile] at nativePositive
  have classification := Tile.Construction.Passes.Fup.Registration.checked_contact root.side k hk
      input
    assigned past (decodeEntry ((entries root pass column)[r.index.val]'indexBound))
    (decodeEntry ((stationRoute root pass column)[r.index.val+1]'
      (route_bound root pass column r.index.val indexBound))) out row step
    (route_next_owned root pass column r.index.val indexBound)
    (history.placement c).tile e stock nativePositive notInput

  have frameEq : r.frame = root.fupFrame pass := by
    simp only [Dispatch.Occurrence.frame, source, Dispatch.SourcePiece.frame]
  have frameDirection (d : Direction 3) :
      r.frame.direction d = Tile.Construction.Passes.Fup.Contact.R root.side d := by
    rw [frameEq]
    change Tile.Construction.Family.OwnedFrame.turnJ root.frame.turn d = _
    rw [root.frame_eq, Tile.Construction.Passes.Fup.Contact.cbpFrame_eq]
  let d := (Tile.Construction.Passes.Fup.Contact.R root.side).symm e
  have direction : r.frame.direction d = e :=
    (frameDirection d).trans (Equiv.apply_symm_apply _ _)
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset root pass column)
        (nbr (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1 d)) := by
    have oldPosition : r.position = r.frame.place
        (Position.translate (offset root pass column)
          (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1) :=
      congrArg (fun m : StringMove => r.frame.place m.1) oldLocal
    rw [position, oldPosition, ← direction]
    change nbr (r.frame.place
      (Position.translate (offset root pass column)
        (decodeEntry ((entries root pass column)[r.index.val]'indexBound)).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,
        Tile.Construction.Passes.Fup.Registration.translate_nbr]

  rcases classification with ⟨forward, exactTile⟩ | blocked
  · obtain ⟨after, href, hparent, hnone, graph, afterFrame, predecessor, afterMove⟩ :=
      station_next (code := code) r (.birth (history.rank c)) root pass column source
    have dout : d = out := by
      dsimp [d]
      rw [forward]
      exact Equiv.symm_apply_apply _ _
    have childPosition : (history.placement c).position = after.position := by
      rw [placed, dout, step.1]
      change r.frame.place
        (move root pass column ((stationRoute root pass column)[r.index.val+1]'
          (route_bound root pass column r.index.val indexBound))).1 =
        after.frame.place after.localMove.1
      rw [afterFrame, afterMove]
    have childTile : (history.placement c).tile = after.tile :=
      exactTile.trans (congrArg Prod.snd afterMove).symm
    have predecessorPosition : r.position = after.predecessorPosition := by
      change r.frame.place r.localMove.1 =
        after.frame.place after.predecessorLocal
      rw [afterFrame, predecessor]
    have incoming : after.inputFace = e.opposite := by
      apply inputFace_eq_of_placed_nbr
      rw [← predecessorPosition, ← childPosition, position, nbr_nbr_opposite]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph, hparent, predecessorPosition, ?_, ?_⟩
      · rw [incoming, ← childPosition, position, nbr_nbr_opposite]
      · obtain ⟨label, hparentFace, hchildFace⟩ :=
          Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
        refine ⟨label, ?_, ?_⟩
        · rw [incoming, ← childTile]
          exact hchildFace
        · rw [incoming, Direction.opposite_opposite]
          exact hparentFace
    exact ⟨after, successor, href, hparent, hnone, Prod.ext childPosition childTile⟩
  · rcases origin _ blocked with fixed | prior
    · obtain ⟨q, member, point⟩ := List.mem_map.mp fixed
      apply False.elim
      apply station_blocker_not_birth T c a haN ha r reg root pass column source q member
      rw [← frameEq]
      change r.frame.place (Position.translate (offset root pass column) (cellPos q)) = _
      rw [point]
      exact placed.symm
    · have listed : (history.placement c).position ∈
          (AuthSource.dispatch r : AuthSource code hcode hseed).prior := by
        rw [placed]
        obtain ⟨entry, member, point⟩ := List.mem_map.mp prior
        let ordinal : Nat := r.index.val
        have mapEq := congrArg (fun piece : Dispatch.SourcePiece =>
          (piece.moves.take ordinal).map (fun m => r.frame.place m.1)) source
        change _ ∈ (r.source.moves.take ordinal).map (fun m => r.frame.place m.1)
        rw [mapEq, prior_map root pass column ordinal r.frame]
        refine List.mem_map.mpr ⟨entry, member, ?_⟩
        change r.frame.place (Position.translate (offset root pass column)
          (cellPos entry.cell)) = _
        rw [point]
      exact False.elim
        (fresh (List.mem_cons_of_mem _ (List.mem_append_right _ listed)))

/-- The original station-parent SourceRegistration branch:
all passes, both actual parities, every column, every local ordinal,
with the original prior, raw parent, whole-node binding and selected root. -/
theorem raw_fup_station_admitted_proof (raw : RawSkeleton history) {N : Nat}
    (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after, successor, href, hparent, hnone, node⟩ :=
    raw_fup_station_node T c hc a ha parent r registered root pass column source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
    (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.dispatch r after successor
  · intro d hd
    cases hd
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

end

end Tile.Construction.Passes.Fup.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.StationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.Construction.Passes.Fup.StationRegistration.Route in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N) (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c) (parent : (raw.parent c).atom.ref = .birth (history.rank a)) (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r) (root : Dispatch.Root) (pass : Fin 9) (column : Fin (root.fupWord pass).bits.length) (source : r.source = .fupStation root pass column),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted_proof
end
