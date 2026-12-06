-- Prove2me | solution 1 for Tile.Construction.Race.ApexFibre.apexEdge_U0
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:49:36.266538+00:00
-- url     : https://prove2.me/submissions/2369b5dd-5f9b-46ce-86f6-67a446b574f5

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_75.hex_7c.Def_Tile_Construction_Labels_LabelOwnershipR1PrefixEvenStitch
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Theorems.hex_5f.hex_44.Thm_Tile_Construction_Prefix_EvenSourceLabels_family_stem
import Theorems.hex_9a.hex_6f.Thm_Tile_Construction_Family_FamNativeCentre_z10bEdgeFree_proof
import Theorems.hex_a0.hex_7b.Thm_Tile_Construction_Family_FamNativeCentre_fEdgeFree_proof
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Iterators.Lemmas.Consumers.Loop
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
import Mathlib
import Mathlib.Data.List.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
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
import Init.Data.List.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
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
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Init.Data.List.Sublist
import Init.GetElem
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Lean
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Batteries.Data.Fin.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Rat.Basic
import Init.Ext
import Init.Tactics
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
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

-- source: Tile.Construction.Labels.ProbeTailStringReplacePrefix
section

set_option autoImplicit false

open String String.Slice.Pattern String.Slice.Pattern.Model

namespace Tile.Construction.Labels.ProbeTailStringReplacePrefix

theorem slice_concat (s : String.Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
        (s.slice a c (String.Slice.Pos.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, String.Slice.toByteArray_copy_slice]
  symm
  apply ByteArray.extract_eq_extract_append_extract
  · exact hab
  · exact hbc

/-- Induct along the valid search partition: no match begins before the chosen
boundary, so all bytes before that boundary are copied unchanged. -/
theorem steps_prefix (s : String.Slice) (pat r : String) (pos : s.Pos)
    (xs : List (SearchStep s)) (hv : IsValidSearchFrom pat pos xs)
    (bound : s.Pos) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, renderSteps s r xs = (s.slice pos bound hb).copy ++ tail := by
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [renderSteps]⟩
  | @matched xs a b hm hv ih =>
    have he : a = bound := by
      by_contra h
      exact hn a (by grind) (by grind) hm.matchesAt
    subst bound
    exact ⟨renderSteps s r (.matched a b :: xs), by simp [String.Slice.copy_slice_self]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : bound ≤ b
    · refine ⟨(s.slice bound b hbb).copy ++ renderSteps s r xs, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [← String.append_assoc, slice_concat s a bound b hb hbb]
    · have hbb : b ≤ bound := by grind
      obtain ⟨tail, ht⟩ := ih hbb (fun q hq hqb => hn q (by grind) hqb)
      refine ⟨tail, ?_⟩
      change (s.slice! a b).copy ++ renderSteps s r xs = _
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      rw [ht, ← String.append_assoc, slice_concat]

theorem fold_render (s : Slice) (r : String) (xs : List (SearchStep s)) (acc : String) :
    xs.foldl (fun a x => a ++ renderStep s r x) acc = acc ++ renderSteps s r xs := by
  induction xs generalizing acc with
  | nil => simp [renderSteps]
  | cons x xs ih => simp [List.foldl_cons, ih, renderSteps, String.append_assoc]

/-- The library replacement fold equals concatenation of rendered search steps. -/
theorem replace_render (s : Slice) (pat r : String) :
    s.replace pat r = renderSteps s r (ToForwardSearcher.toSearcher pat s).toList := by
  unfold Slice.replace
  trans (ToForwardSearcher.toSearcher pat s).fold
    (fun a x => a ++ renderStep s r x) ""
  · congr 1
    funext a x
    cases x <;> simp [renderStep, String.appendSlice_eq, ToSlice.toSlice]
  · rw [← Std.Iter.foldl_toList, fold_render]
    simp

/-- Transfer the search-model invariant to the actual replacement operation. -/
theorem replace_prefix_of_no_match (s : Slice) (pat r : String) (hp : pat ≠ "")
    (bound : s.Pos)
    (hn : ∀ q, q < bound → ¬ MatchesAt pat q) :
    ∃ tail, s.replace pat r = (s.sliceTo bound).copy ++ tail := by
  obtain ⟨tail, ht⟩ := steps_prefix s pat r s.startPos _
    ((ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s) bound
    (Slice.Pos.startPos_le _) (fun q _ hq => hn q hq)
  refine ⟨tail, ?_⟩
  rw [replace_render, ht, Slice.slice_startPos]

/-- Replacing a nonempty needle preserves a prefix when the needle's first
byte does not occur in that prefix.  This public form is shared by the LFT
copy proof and the RET side-label transport. -/
theorem replace_prefix_of_first_byte (p tail pat r : String)
    (hp : 0 < pat.toByteArray.size)
    (hn : ∀ i (hi : i < p.toByteArray.size), p.toByteArray[i] ≠ pat.toByteArray[0]) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  have hpat : pat ≠ "" := by
    intro he
    subst pat
    contradiction
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, q < bound → ¬ MatchesAt pat q := by
    intro q hq hm
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hs, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    have hzero := hb 0 hp
    simp only [Nat.add_zero] at hzero
    simp only [he, String.toByteArray_append] at hzero
    rw [ByteArray.getElem_append_left hqi] at hzero
    exact hn _ hqi hzero.symm
  obtain ⟨rest, hrest⟩ := replace_prefix_of_no_match s pat r hpat bound hno
  refine ⟨rest, ?_⟩
  change s.replace pat r = p ++ rest
  rw [hrest, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Tile.Construction.Labels.ProbeTailStringReplacePrefix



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

-- source: Tile.Construction.Return.RetReplacePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetReplacePrefix

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem concat_slices (s : Slice) (a b c : s.Pos)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy =
          (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, concat_slices]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, concat_slices]

theorem hit_then_keep (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos mid bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs)
    (hm : IsLongestMatchAt pat pos mid) (hb : mid ≤ bound)
    (hn : ∀ q, mid ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = r ++ ((s.slice mid bound hb).copy ++ tail) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos =>
    exact False.elim ((Std.not_lt_of_ge mid.le_endPos) hm.lt)
  | @matched xs a b hab hv =>
    have he : b = mid := hab.eq hm
    subst b
    obtain ⟨tail, ht⟩ := keep_from pat r hp s mid bound xs hv hb hn
    refine ⟨tail, ?_⟩
    change r ++ output r xs = r ++ ((s.slice mid bound hb).copy ++ tail)
    rw [ht]
  | @mismatched xs a b hab hnom hv =>
    exact False.elim (hnom pos (Std.le_refl _) hab hm.matchesAt)

/-- Replace the leading needle, then retain a protected stem. The tail is
arbitrary and may itself contain any number of later replacement needles. -/
theorem replace_hit_keep (pat p tail r : String)
    (hp : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ rest, (pat ++ (p ++ tail)).replace pat r = r ++ (p ++ rest) := by
  let s := (pat ++ (p ++ tail)).toSlice
  have he : s.copy = pat ++ (p ++ tail) := String.copy_toSlice
  let mid := Slice.Pos.ofEqAppend he
  have he' : s.copy = (pat ++ p) ++ tail :=
    he.trans (String.append_assoc ..).symm
  let bound := Slice.Pos.ofEqAppend he'
  have hmb : mid ≤ bound := by
    change pat.utf8ByteSize ≤ (pat ++ p).utf8ByteSize
    simp
  have hfirst : (s.slice s.startPos mid (Slice.Pos.startPos_le _)).copy = pat := by
    rw [Slice.slice_startPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]
  have hm : IsLongestMatchAt pat s.startPos mid := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    simpa only [Slice.toByteArray_copy_slice] using
      congrArg String.toByteArray hfirst
  have hsegment : (s.slice mid bound hmb).copy = p := by
    have hh := concat_slices s s.startPos mid bound (Slice.Pos.startPos_le _) hmb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq] at hh
    exact (String.append_right_inj pat).mp hh
  have hno : ∀ q : s.Pos, mid ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q hlo hhi hmq
    have hlo' : pat.toByteArray.size ≤ q.offset.byteIdx := hlo
    have hhi' : q.offset.byteIdx < pat.toByteArray.size + p.toByteArray.size := by
      change q.offset.byteIdx < (pat ++ p).utf8ByteSize at hhi
      simpa using hhi
    have hrel : q.offset.byteIdx - pat.toByteArray.size < p.toByteArray.size := by
      omega
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hrel
    obtain ⟨hmatch_bound, hbytes⟩ :=
      (ForwardStringSearcher.matchesAt_iff_getElem hp).mp hmq
    have hz := hbytes k hk
    have key : s.copy.toByteArray =
        pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray) := by
      rw [he, String.toByteArray_append, String.toByteArray_append]
    have hind : q.offset.byteIdx + k - pat.toByteArray.size =
        (q.offset.byteIdx - pat.toByteArray.size) + k := by omega
    have hwhole_idx : q.offset.byteIdx + k < s.copy.toByteArray.size := by
      omega
    have hwhole : q.offset.byteIdx + k <
        (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray)).size := by
      rw [← key]
      exact hwhole_idx
    have hinner_bound : q.offset.byteIdx + k - pat.toByteArray.size <
        (p.toByteArray ++ tail.toByteArray).size := by
      simp only [ByteArray.size_append]
      omega
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk,
      getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    have hleft : q.offset.byteIdx + k - pat.toByteArray.size < p.toByteArray.size := by
      rw [hind]
      exact hqk
    have houter :
        getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
            (q.offset.byteIdx + k) hwhole =
          getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := by
      exact ByteArray.getElem_append_right (by omega)
    have hinner :
        getElem (p.toByteArray ++ tail.toByteArray)
            (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
      ByteArray.getElem_append_left hleft
    have hidx : q.offset.byteIdx - pat.toByteArray.size + k =
        q.offset.byteIdx + k - pat.toByteArray.size := by omega
    have hfin :
        (⟨q.offset.byteIdx - pat.toByteArray.size + k, hqk⟩ :
          Fin p.toByteArray.size) =
        ⟨q.offset.byteIdx + k - pat.toByteArray.size, hleft⟩ :=
      Fin.ext hidx
    have hsame :
        p.toByteArray[q.offset.byteIdx - pat.toByteArray.size + k]'hqk =
          p.toByteArray[q.offset.byteIdx + k - pat.toByteArray.size]'hleft :=
      congrArg (fun i : Fin p.toByteArray.size => p.toByteArray[i.val]'i.isLt) hfin
    calc
      getElem p.toByteArray (q.offset.byteIdx - pat.toByteArray.size + k) hqk =
          getElem p.toByteArray (q.offset.byteIdx + k - pat.toByteArray.size) hleft :=
        hsame
      _ = getElem (p.toByteArray ++ tail.toByteArray)
          (q.offset.byteIdx + k - pat.toByteArray.size) hinner_bound := hinner.symm
      _ = getElem (pat.toByteArray ++ (p.toByteArray ++ tail.toByteArray))
          (q.offset.byteIdx + k) hwhole := houter.symm
  have hv :=
    (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ :=
    hit_then_keep pat r hp s s.startPos mid bound _ hv hm hmb hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hp _ hv, hr, hsegment]

end Tile.Construction.Return.RetReplacePrefix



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

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

/-- These checks concern only the fixed grammar heads, never dictionary
entries or generated payloads. Each head extends a permitted 16-char stem. -/
theorem Head.prefix (h : Head) : ∃ p ∈ prefixes16, p <+: h.text.toList := by
  cases h <;> decide

/-- Fixed role heads separate from the nine external namespace/interface
heads. The lo role's state-family split supplies its stronger separation. -/
theorem Head.separated (h : Head) :
    ∀ q ∈ premiseStems, ¬ q <+: h.text.toList ∧ ¬ h.text.toList <+: q := by
  cases h <;> decide

/-- A role's fixed head and closing bracket imply all eight old Shape
consequences, for an arbitrary interior payload. -/
theorem ordinary_shape (h : Head) (body : String) :
    Shape (h.text ++ body ++ "]") := by
  obtain ⟨p, hp, rest, hr⟩ := h.prefix
  refine ⟨⟨p, hp, rest ++ body.toList ++ [']'], ?_⟩, ?_, ?_⟩
  · simp only [String.toList_append]
    rw [← hr]
    simp only [List.append_assoc]
    rfl
  · left
    simp [String.toList_append]
  · intro q hq
    simpa only [String.toList_append, List.append_assoc] using
      separated_append (h.separated q hq) (body.toList ++ ("]" : String).toList)

/-- Exact unparameterized spellings have the same grammar properties. -/
theorem descriptor_shape {i : Nat} (d : Descriptor i) : Shape (render i d) := by
  cases d with
  | ordinary _ h body => exact ordinary_shape h body
  | r2Port =>
      refine ⟨⟨"c43-r1-r2-port[]".toList, by decide, "".toList, by decide⟩,
        by decide, by decide⟩
  | continueEven =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[e,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | continueOdd =>
      refine ⟨⟨"c43-r1-reset-sta".toList, by decide, "rt[o,continue]".toList, by decide⟩,
        by decide, by decide⟩
  | seed =>
      refine ⟨⟨"Q6SER-instance:s".toList, by decide, "eed-link".toList, by decide⟩,
        by decide, by decide⟩

/-- Every actual descriptor-tree lookup satisfies the same shape predicate;
the tree theorem is instantiated with the proved constructor theorem. -/
theorem lookup_shape {n : Nat} (t : LocatedTree Descriptor 0 n)
    {k : Nat} {s : String} (he : (t.render render).get? k = some s) : Shape s := by
  exact LocatedTree.lookup_property render (fun _ s => Shape s)
    (fun _ d => descriptor_shape d) t he

/-- The existing out-of-range convention is kept explicitly. -/
theorem lookup_default_shape {n : Nat} (t : LocatedTree Descriptor 0 n) (k : Nat) :
    ((t.render render).get? k).getD "" = "" ∨
      Shape (((t.render render).get? k).getD "") := by
  cases he : (t.render render).get? k with
  | none => exact Or.inl rfl
  | some s => exact Or.inr (lookup_shape t he)

end Tile.Checker.Q6LabelDescriptor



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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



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

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- One exact serializer boundary preserves the installed list, including its
order. Receiver reasoning below this boundary uses only typed constructors. -/
theorem keys_eq : keys = Tile.Construction.Family.FamiliesSmall.legKeys := by decide +kernel

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.EvenCodebookPremises
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

theorem prefixes16_length : ∀ p ∈ prefixes16, p.length = 16 := by decide

theorem shape_getElem {s : String} (h : Shape s) :
    ∃ p ∈ prefixes16, ∀ k, k < 16 → s.toList[k]? = p[k]? := by
  obtain ⟨p, hp, rest, hs⟩ := h.1
  refine ⟨p, hp, fun k hk => ?_⟩
  rw [hs, List.getElem?_append_left (by rw [prefixes16_length p hp]; exact hk)]

theorem edge_toList : ("c43-r1-edge[R5-apex39," : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e',
      'x', '3', '9', ','] := by decide +kernel

namespace Hard

end Hard

namespace BF

end BF

namespace Gate

end Gate

namespace Z

end Z

namespace Centre

end Centre

namespace Edge

/-- Every sixteen-character prefix differs from the edge stem at some position below `16`
(one Boolean check over the list, then unpacked). -/
theorem prefixes16_sep_check :
    prefixes16.all (fun p => (List.range 16).any (fun k => match p[k]? with
      | some c => decide (some c ≠ edgeChars[k]?)
      | none => false)) = true := by
  decide +kernel

theorem prefixes16_sep :
    ∀ p ∈ prefixes16, ∃ k, k < 16 ∧ ∃ c, p[k]? = some c ∧ some c ≠ edgeChars[k]? := by
  intro p hp
  have h := List.all_eq_true.mp prefixes16_sep_check p hp
  obtain ⟨k, hk, hb⟩ := List.any_eq_true.mp h
  refine ⟨k, List.mem_range.mp hk, ?_⟩
  cases hpk : p[k]? with
  | none =>
    simp only [hpk] at hb
    exact absurd hb (by decide)
  | some c =>
    simp only [hpk, decide_eq_true_eq] at hb
    exact ⟨c, rfl, hb⟩

theorem q6eCodebookEdgeFree (H : CodebookShape) : Q6ECodebookEdgeFree := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · left
    obtain ⟨p, hp, hget⟩ := shape_getElem h
    obtain ⟨i, hi, c, hc, hne⟩ := prefixes16_sep p hp
    refine ⟨i, c, ?_, ?_, ?_⟩
    · rw [edgeStem, edge_toList]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [hget i hi, hc]
    · rw [edgeStem, edge_toList]
      exact hne

end Edge

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Prefix.EvenCodebookDescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

/-- Every actual lookup is empty or has the original character-level Shape. -/
theorem codebookShape : CodebookShape := by
  intro k
  exact Tile.Checker.Q6LabelDescriptor.lookup_default_shape
    Tile.Construction.Prefix.EvenLabelData.labelsDescTree k

theorem q6eCodebookEdgeFree : Edge.Q6ECodebookEdgeFree := Edge.q6eCodebookEdgeFree codebookShape

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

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

/-- A pattern chunk. -/
theorem chunk_pat (pat : String) : Chunk pat pat := Or.inl rfl

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Return.LabelShape
section

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `NoStartIn` is closed under concatenation: each mismatch witness stays inside its part. -/
theorem noStart_append {p q pat : String} (hp : NoStartIn p pat)
    (hq : NoStartIn q pat) : NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simpa only [he] using hne

theorem RetPiece.append {p q : String} (hp : RetPiece p) (hq : RetPiece q) :
    RetPiece (p ++ q) := by
  refine ⟨noStart_append hp.1 hq.1, NoByte.append hp.2.1 hq.2.1, ?_⟩
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨hp.2.2, hq.2.2⟩

theorem retPiece_empty : RetPiece "" := by
  refine ⟨fun q hq => ?_, fun i hi => ?_, by simp⟩
  · simp at hq
  · simp at hi

theorem retPiece_digits : ∀ ds : List Digit, RetPiece (digitsText ds)
  | [] => retPiece_empty
  | d :: ds => by
    refine RetPiece.append ?_ (retPiece_digits ds)
    unfold RetPiece
    cases d <;> decide +kernel

theorem retPiece_body (b : Body) : RetPiece b.spell := by
  cases b with
  | chain family digits =>
    refine RetPiece.append ?_ (RetPiece.append ?_ (retPiece_digits digits))
    · unfold RetPiece
      cases family <;> decide +kernel
    · unfold RetPiece; decide +kernel
  | port name =>
    unfold RetPiece
    cases name <;> decide +kernel

theorem retStem_size {p : String} (hp : RetStem p) : 0 < p.utf8ByteSize := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem retStem_piece {p : String} (hp : RetStem p) : RetPiece p := by
  unfold RetPiece
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- **The shape of every return label**, from `Tile.Construction.Return.RoleData.decode`'s
grammar. -/
theorem labelName_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.RoleData.labelName k = "c43-r1-PRB:win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++
          (p ++ rest) ∧
        RetStem p ∧ RetPiece rest) := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  by_cases hc : k = Tile.Construction.Return.RoleData.centreIndex
  · rw [if_pos hc]
    have hk1 : k.val = 1 := by rw [hc]; rfl
    exact Or.inr ⟨by omega, "R5-centre-port[", "]", by decide +kernel,
      Or.inr (Or.inr rfl), hclose⟩
  · rw [if_neg hc]
    have hk1 : k.val ≠ 1 := fun h => hc (Fin.ext (by rw [h]; rfl))
    unfold Tile.Construction.Return.RoleData.decodeNonCentre
    by_cases h2 : k.val < 2
    · rw [if_pos h2]
      exact Or.inl ⟨by omega, rfl⟩
    · rw [if_neg h2]
      by_cases h289 : k.val < 289
      · rw [if_pos h289]
        exact Or.inr ⟨by omega, "ret[", (Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
            "]", rfl,
          Or.inl rfl, RetPiece.append (retPiece_body _) hclose⟩
      · rw [if_neg h289]
        exact Or.inr ⟨by omega, "seed-link", "", by decide +kernel, Or.inr (Or.inl rfl),
          retPiece_empty⟩

theorem ret_take8 (tail : String) :
    ("c43-r1-RET:" ++ tail).toList.take 8 = ("c43-r1-RET:" : String).toList.take 8 := by
  rw [String.toList_append, List.take_append,
    show 8 - ("c43-r1-RET:" : String).toList.length = 0 by decide +kernel,
    List.take_zero, List.append_nil]

theorem ret_ne_prb (tail : String) : "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 8) he
  simp only [ret_take8] at hh
  exact (by decide +kernel : ("c43-r1-RET:" : String).toList.take 8 ≠
    ("c43-r1-PRB:win-climb[in]" : String).toList.take 8) hh

/-- `stripDriver` on a tagged label: the one leading tag becomes `c43-r1-`, and the text after
it is kept, since no further tag can start in it
(`Tile.Construction.Labels.ReplaceChunks.replace_chunks`). -/
theorem stripDriver_ret (t : String) (ht : NoStartIn t "c43-r1-RET:") (ht0 : 0 < t.utf8ByteSize) :
    Tile.Construction.Return.SourceDecomposition.stripDriver ("c43-r1-RET:" ++ t) = "c43-r1-" ++
        t := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb t)]
  have hpat : ("c43-r1-RET:" : String) ≠ "" := by decide +kernel
  have htne : t ≠ "c43-r1-RET:" := by
    rintro rfl
    obtain ⟨k, hk, -, hne⟩ := ht 0 (by decide +kernel)
    exact hne (by rw [Nat.zero_add])
  have hcat : "c43-r1-RET:" ++ t =
      Tile.Construction.Labels.ReplaceChunks.concat ["c43-r1-RET:", t] := by
    simp [Tile.Construction.Labels.ReplaceChunks.concat]
  rw [hcat, Tile.Construction.Labels.ReplaceChunks.replace_chunks _ _ hpat]
  · simp [Tile.Construction.Labels.ReplaceChunks.render,
      Tile.Construction.Labels.ReplaceChunks.concat, htne]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Tile.Construction.Labels.ReplaceChunks.chunk_pat _
    · exact Or.inr ⟨ht0, ht⟩

/-- The stripped spelling: the PRB substitute, or `c43-r1-`, a stem and a remainder. -/
theorem stripDriver_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
        "c43-r1-win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) =
        ("c43-r1-" ++ p) ++ rest ∧ RetStem p ∧ RetPiece rest) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · left
    refine ⟨h0, ?_⟩
    rw [hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · right
    refine ⟨h0, p, rest, ?_, hs, hr⟩
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.append_assoc]

/-- No byte of a stripped label is `#`. -/
theorem stripDriver_noHash (k : Fin 290) :
    NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · exact NoByte.append (NoByte.append (by decide +kernel) (retStem_piece hs).2.1) hr.2.1

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

end Injective

end Tile.Construction.Return.LabelShape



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

-- source: Tile.Construction.Labels.DRPString
section

set_option autoImplicit false

namespace Tile.Construction.Labels.DRPString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

set_option backward.isDefEq.respectTransparency false in
theorem mem_stock_base_iff (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨ t = repairedHead := by
  rw [base, Tile.Construction.Family.Family.stock_union, Finset.mem_union,
    Tile.Construction.Family.Family.mem_stock_restrict,
        Tile.Construction.Family.Family.stock_ofList]
  change (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨
    t ∈ ([repairedHead] : List (PhysicalTile 3 String)).toFinset ↔ _
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert]
  simp

theorem stock_frame (j : Fin 4) :
    (frame j).stock = base.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  exact Tile.Construction.Frames.Frozen.stock_family j base

theorem mem_stock_frame_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (frame j).stock ↔
      (∃ i : SourceRole, keepRaw i ∧ Tile.Construction.Frames.Frozen.tile j (rawGen i) = t) ∨
      Tile.Construction.Frames.Frozen.tile j repairedHead = t := by
  rw [stock_frame, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (mem_stock_base_iff s).mp hs with ⟨i, hi, rfl⟩ | rfl
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨rawGen i, (mem_stock_base_iff _).mpr (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨repairedHead, (mem_stock_base_iff _).mpr (Or.inr rfl), rfl⟩

end Tile.Construction.Labels.DRPString



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- A landing reader emits only its source input and output ports. -/
theorem sound : family.FaceLabelsIn allows := by
  intro i e l h
  change (reader (parity i) false e).map labelSpell = some l at h
  rw [reader_eq_raw] at h
  simp only [rawTile] at h
  split_ifs at h with hz hx
  · exact ⟨parity i, Or.inr ⟨hz, (Option.some.inj h).symm⟩⟩
  · exact ⟨parity i, Or.inl ⟨hx, (Option.some.inj h).symm⟩⟩
  · cases h

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

/-- The installed base inherits its contract from the semantic reader family. -/
theorem installed_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn allows := by
  intro i e l h
  obtain ⟨r, hr⟩ := installed_reindex i
  rw [hr] at h
  exact sound r e l h

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem not_prefix_of_incomp {q : List Char} (hq : Incomp q) {l : String}
    (hl : ∃ p ∈ stemsC, ∃ rest : String, l = String.ofList p ++ rest) : ¬ q <+: l.toList := by
  obtain ⟨p, hp, rest, rfl⟩ := hl
  intro hpre
  rw [String.toList_append, String.toList_ofList] at hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append p rest.toList) with h | h
  · exact (hq p hp).2 h
  · exact (hq p hp).1 h

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- Transport a frame-zero grammar through the source's physical rotation and
label suffix. The source grammar is stated on generator faces, independently
of stock and fibres. -/
theorem framed_sound (F : Tile.Construction.Family.Family String)
    (P : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j F).FaceLabelsIn
      (fun e l => ∃ s,
        P ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            j.val)).symm e) s ∧
        l = Tile.Construction.Frames.Frozen.label j s) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : F.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, hF i _ s hs, hl.symm⟩

/-- The installed landing pair inherits its grammar by reindexing the two
literal keys to the native odd and restored direct-even HEAD readers. -/
theorem q6dSource_sound : Tile.Construction.Family.FamiliesSmall.q6dFamily.FaceLabelsIn
    q6dSourceAllows := by
  exact Tile.Construction.Prefix.Decrement.installed_sound

/-- One proof covers the Q6D source and all of its physical frame images. -/
theorem q6d_sound (j : Fin 4) :
    (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
      else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    have h0 := framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily
      q6dSourceAllows q6dSource_sound (0 : Fin 4)
    intro i e l h
    apply h0 i e l
    simpa [Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simp only [hj, if_false]
    change
        (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Family.FamiliesSmall.q6dFamily).FaceLabelsIn (q6dAllows j)
    intro i e l h
    exact framed_sound Tile.Construction.Family.FamiliesSmall.q6dFamily q6dSourceAllows
        q6dSource_sound j i e l h

/-- Exact registry target: every installed Q6D frame has the semantic
even/odd HEAD landing labels on the rotated source faces. -/
theorem q6d_installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)).FaceLabelsIn
        (q6dAllows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily
    else Tile.Construction.Frames.FrozenFamilies.frame .q6d j).FaceLabelsIn (q6dAllows j)
  exact q6d_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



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

-- source: Tile.Construction.Prefix.PrefixLo3ForeignStrings
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6Lo3ForeignResidual

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Labels.Inventory

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- If the initial search interval is a match, replacement begins with the
replacement text, regardless of subsequent matches. -/
theorem output_leading_prefix (pat replacement : String) (hp : pat ≠ "")
    (source : String.Slice) (pos q : source.Pos) (steps : List (SearchStep source))
    (hq : IsLongestMatchAt pat pos q) (hv : IsValidSearchFrom pat pos steps) :
    ∃ tail, output replacement steps = replacement ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  cases hv with
  | endPos => exact False.elim (Std.not_lt_of_ge q.le_endPos hq.lt)
  | @matched steps a b hm hv =>
    exact ⟨output replacement steps, by simp [output, chunk]⟩
  | mismatched hab hn hv =>
    exact False.elim (hn _ (Std.le_refl _) hab hq.matchesAt)

/-- Replacing a nonempty initial token preserves its replacement as a prefix. -/
theorem replace_initial_prefix (pat tail replacement : String) (hp : pat ≠ "") :
    ∃ rest, (pat ++ tail).replace pat replacement = replacement ++ rest := by
  let source := (pat ++ tail).toSlice
  have he : source.copy = pat ++ tail := String.copy_toSlice
  let q := String.Slice.Pos.ofEqAppend he
  have hq : IsLongestMatchAt pat source.startPos q := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
    have hc := congrArg String.toByteArray
      (String.Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq
    simpa only [← String.Slice.slice_startPos, String.Slice.toByteArray_copy_slice,
      String.Slice.offset_startPos, String.Pos.Raw.byteIdx_zero] using hc
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hp).isValidSearchFrom_toList source
  rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
  exact output_leading_prefix pat replacement hp source source.startPos q _ hq hv

end Tile.Construction.Prefix.Q6Lo3ForeignResidual



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

end SeedEq

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem seedLabel_dir (m : ℕ) : seedLabel ("SEED:" ++
    Tile.Construction.Family.Seed.directionName m) := by
  unfold Tile.Construction.Family.Seed.directionName seedLabel
  split <;> decide

theorem normalize_seed (m : ℕ) :
    Tile.Construction.Family.Seed.normalize ("SEED:" ++
        Tile.Construction.Family.Seed.directionName m) =
      "SEED:" ++ Tile.Construction.Family.Seed.directionName m := by
  unfold Tile.Construction.Family.Seed.directionName
  split <;> decide

/-- Reading a generator tile: the face value is one of its six entries, the sixth only on
`+z`. -/
theorem tile_face (f : Fin 6 → GluePort String) (d : Direction 3) (a : String)
    (h : Tile.Construction.Family.Seed.tile f d = some a) :
    ∃ k : Fin 6, f k = some a ∧ (k.val = 5 → d = Tile.Construction.Seed.Closure.up) := by
  unfold Tile.Construction.Family.Seed.tile at h
  split_ifs at h with h0 h1 h2 h3 h4
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨2, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨3, h, fun h' => absurd h' (by decide)⟩
  · exact ⟨4, h, fun h' => absurd h' (by decide)⟩
  · refine ⟨5, h, fun _ => ?_⟩
    rcases d with ⟨ax, sg⟩
    fin_cases ax <;> cases sg <;> simp_all [xm, xp, ym, yp, zm, Tile.Construction.Seed.Closure.up]

/-- **SEED side.**  Off `+z`, every face of an installed SEED type is a seed bond. -/
theorem seed_side (u : TileType 3 (GluePort String))
    (hu : u ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock)
    (d : Direction 3) (ℓ : String) (h : u d = some ℓ) (hd : d ≠ Tile.Construction.Seed.Closure.up) :
    seedLabel ℓ := by
  rw [Tile.Construction.Family.SeedFrozenRoots.seedFamily,
      Tile.Construction.Family.Family.stock_union] at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · rw [Tile.Construction.Family.Seed.seedFamily_eq] at hu
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    change (Tile.Construction.Family.Seed.rawFamily.gen i d).map
        Tile.Construction.Family.Seed.normalize = some ℓ at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases i with ⟨parent, mask⟩ | ⟨parent, mask, tag⟩ | mask
    · change Tile.Construction.Family.Seed.node parent mask d = some a at ha
      unfold Tile.Construction.Family.Seed.node at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
    · change Tile.Construction.Family.Seed.root parent mask tag d = some a at ha
      unfold Tile.Construction.Family.Seed.root at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
    · change Tile.Construction.Family.Seed.centre mask d = some a at ha
      unfold Tile.Construction.Family.Seed.centre at ha
      obtain ⟨k, hk, h5⟩ := tile_face _ d a ha
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at hk
           subst hk
           rw [normalize_seed]
           exact seedLabel_dir _)
  · change u ∈ ([Tile.Construction.Family.SeedFrozenRoots.tdnRoot 0,
      Tile.Construction.Family.SeedFrozenRoots.tdnRoot 1,
      Tile.Construction.Family.SeedFrozenRoots.oddRoot 0,
          Tile.Construction.Family.SeedFrozenRoots.oddRoot 1].toFinset) at hu
    have hroot : ∀ (p : Fin 5) (m : Fin 16) (launch : String),
        u = Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch p m launch → seedLabel ℓ := by
      intro p m launch hu'
      subst hu'
      unfold Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch at h
      obtain ⟨k, hk, h5⟩ := tile_face _ d ℓ h
      try simp only at hk
      split_ifs at hk
      all_goals first
        | exact absurd (h5 (by assumption)) hd
        | (simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at hk
           subst hk
           exact seedLabel_dir _)
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl
    · exact hroot _ _ _ rfl

theorem drp_drp (a : String) : drpLabel (Tile.Construction.Labels.DRPString.drp a) := ⟨a, rfl⟩

theorem SourcePre.lit {p a : String} (h : p.toList <+: a.toList) :
    SourcePre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem SourcePre.append {p a : String} (h : SourcePre p a) (tail : String) :
    SourcePre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

theorem nativeLabel_drp (g : Tile.Construction.Prefix.ProbeReader.Label) :
    drpLabel (Tile.Construction.Labels.DRPSourceNative.nativeLabel g) := by
  have hp : SourcePre "c43-r1-" (Tile.Construction.Prefix.ProbeReader.labelSpell g) := by
    cases g with
    | north port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
              Tile.Construction.Prefix.ProbeReader.northBase]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | guide p s port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | resetStart p k =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      simp only [String.append_assoc]
      exact SourcePre.append (SourcePre.lit (by decide)) _
  obtain ⟨tail, ht⟩ := hp
  obtain ⟨rest, hr⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
    "c43-r1-" tail "PROBE6.BAD" "DRP.c" (by decide) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> decide +kernel +revert)
  obtain ⟨out, ho⟩ := Tile.Construction.Prefix.Q6Lo3ForeignResidual.replace_initial_prefix
    "c43-r1-" rest "c43-r1-DRP:" (by decide)
  unfold Tile.Construction.Labels.DRPSourceNative.nativeLabel
  rw [ht,hr,ho]
  exact ⟨out, rfl⟩

theorem native_tile_drp (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    DTile (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact Or.inr (nativeLabel_drp g)

theorem station_drp (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : DTile t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_tile_drp u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_tile_drp u
  · intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact Or.inr (drp_drp _)

theorem serial_drp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : finalFace.1 = zp ∨ drpLabel finalFace.2) (i : Fin points.length) :
    DTile (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact Or.inr hin
    | exact Or.inr (hedge _)
    | (rcases hfinal with hf | hf
       · exact Or.inl (by rw [← hf]; assumption)
       · exact Or.inr hf)

theorem serial_list_drp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : finalFace.1 = zp ∨ drpLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : DTile t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_drp points producer incoming edge finalFace hin hedge hfinal i

theorem fork_drp (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : DTile t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact Or.inr (drp_drp s)

theorem route_drp (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeTiles p cont n) : DTile t := by
  simp only [Tile.Construction.Labels.DRPString.routeTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
      (Or.inr (drp_drp _)) t ht
  · apply fork_drp
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
        (Or.inr (drp_drp _)) t ht
    · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _)
        (Or.inr (drp_drp _)) t ht
    · apply fork_drp
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · exact serial_list_drp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (Or.inl rfl) t ht

theorem raw_drp (i : Tile.Construction.Labels.DRPString.SourceRole) :
    DTile (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_drp _ _ _ (List.getElem_mem k.isLt)
  · exact route_drp _ _ _ _ (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
  · intro d a ha
    simp only [Tile.Construction.Labels.DRPString.rawGen,
        Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile]
        at ha
    split_ifs at ha <;>
      first
        | exact Or.inl (by assumption)
        | (cases ha; exact Or.inr (drp_drp _))

theorem repaired_drp : DTile Tile.Construction.Labels.DRPString.repairedHead := by
  intro d a ha
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha <;>
    first
      | exact Or.inl (by assumption)
      | (cases ha; exact Or.inr (drp_drp _))

/-- **DRP side.**  Off `+z`, every face of an installed DRP type (any frame) carries a
`c43-r1-DRP:` label. -/
theorem drp_side (j : Fin 4) (u : TileType 3 (GluePort String))
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)).stock)
    (d : Direction 3) (ℓ : String) (h : u d = some ℓ) (hd : d ≠ Tile.Construction.Seed.Closure.up) :
    drpLabel ℓ := by
  change u ∈ (Tile.Construction.Labels.DRPString.frame j).stock at hu
  have hzp : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm Tile.Construction.Seed.Closure.up = zp := by
    fin_cases j <;> rfl
  have hd' : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm d ≠ zp := by
    intro he
    rw [← hzp] at he
    exact hd ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm.injective he)
  have key : ∀ s : PhysicalTile 3 String, DTile s → u = Tile.Construction.Frames.Frozen.tile j s →
      drpLabel ℓ := by
    intro s hs hus
    subst hus
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hs _ a ha with hz | ⟨out, rfl⟩
    · exact absurd hz hd'
    · exact ⟨out ++ Tile.Construction.Frames.Frozen.suffix j, by
        simp [Tile.Construction.Frames.Frozen.label, String.append_assoc]⟩
  rcases (Tile.Construction.Labels.DRPString.mem_stock_frame_iff j u).mp hu with ⟨i, -, hi⟩ | hi
  · exact key _ (raw_drp i) hi.symm
  · exact key _ repaired_drp hi.symm

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- Every `SEED:` bond begins with `'S'`. -/
theorem seedLabel_head (ℓ : String) (h : seedLabel ℓ) :
    ℓ.toList.take 1 = ['S'] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

/-- Every `LEG` source label is spelled `"c43-word-"` followed by its name. -/
theorem leg_spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide

theorem legKeys_prefix : ∀ t ∈ Tile.Construction.Family.FamiliesSmall.legKeys, ∀ (e : Direction 3)
    (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList := by
  intro t ht e l hl
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  obtain ⟨lab, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l hl
  exact leg_spell_prefix lab

/-- Every generator face of `Tile.Construction.Family.FamiliesSmall.legFamily` spells
`"c43-word-" ++ rest`. -/
theorem legFamily_prefix (i : Tile.Construction.Family.FamiliesSmall.legFamily.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some l) : ∃ rest, l =
        "c43-word-" ++ rest := by
  have hmem : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hmem2 : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legKeys := by
    unfold Tile.Construction.Family.FamiliesSmall.legFamily at hmem
    rwa [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset] at hmem
  have htake := legKeys_prefix _ hmem2 e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) := String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

open Tile.Construction.Prefix.Stitch in
theorem q6eStitch_source_prefix (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) :
    (∃ rest, l = "c43-r1-r" ++ rest) ∨ (∃ rest, l = "c43-r1-Q" ++ rest) := by
  have hQsplit : "c43-r1-Q6SER-working-reset-even[" =
      "c43-r1-Q" ++ "6SER-working-reset-even[" := by decide
  have hret : "c43-r1-Q6SER-direct-return-even[" =
      "c43-r1-Q" ++ "6SER-direct-return-even[" := by decide
  have hrw : ∀ x : String, namespaceReset x = "c43-r1-Q" ++
      ("6SER-working-reset-even[" ++ (x ++ "]")) := by
    intro x
    unfold namespaceReset
    rw [hQsplit]
    simp only [String.append_assoc]
  have hfirst : ∀ p : ResetPhase, (∃ rest, firstLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, firstLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inl ⟨"eset-start[e,Q6SER-complete]", by decide⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | head => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
  have hfinal : ∀ p : ResetPhase, (∃ rest, finalLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, finalLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | head =>
      exact Or.inr ⟨"6SER-direct-return-even[from-head]", by unfold finalLabel; decide⟩
  have hedge : ∀ (p : ResetPhase) (k : Nat),
      ∃ rest, edge p k = "c43-r1-Q" ++ rest := by
    intro p k
    refine ⟨"6SER-working-reset-even[" ++
        (("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]") ++ "]"), ?_⟩
    unfold Tile.Construction.Prefix.Stitch.edge
    exact hrw _
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
        l = edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · by_cases h0 : i.val = 0
      · rw [if_pos h0] at hmem
        rcases hfirst p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
        · exact Or.inl ⟨rest, hmem.trans hrest⟩
        · exact Or.inr ⟨rest, hmem.trans hrest⟩
      · rw [if_neg h0] at hmem
        obtain ⟨rest, hrest⟩ := hedge p (i.val - 1)
        exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hedge p i.val
      exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfinal p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · exact Or.inr ⟨_, hmem.trans (hrw _)⟩
    · rcases hfirst (if b then .lowerFirst else .lowerMiddle) with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfirst .head with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hr
    apply Or.inr
    have hQ6RET : "c43-r1-Q6RET-even[" = "c43-r1-Q" ++ "6RET-even[" := by decide
    cases p with
    | fromHead => exact ⟨"6SER-direct-return-even[from-head]", by rw [← hp]; decide⟩
    | toQ0 => exact ⟨"6SER-direct-return-even[to-q0]", by rw [← hp]; decide⟩
    | entrance i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.entrance i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | middle i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.middle i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | terminal i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.terminal i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | forkIn =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .forkIn ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | continuePort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .continuePort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | stopPort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .stopPort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · exact Or.inr ⟨"6SER-direct-return-even[to-q0]", by rw [← hr]; decide⟩
    · exact Or.inr ⟨"6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]", by rw [← hr]; decide⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

/-- The four prefix facts a label needs for `not_XLabel_of_prefix` at `n = 8`,
packaged so they can be carried through `Tile.Construction.Frames.Frozen`/`.replace` wrappers
before the single closing application. -/
theorem prefixSafe_append {k : String} (tail : String)
    (hpos : 1 ≤ k.toList.length) (hS : k.toList.take 1 ≠ ['S'])
    (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    1 ≤ (k ++ tail).toList.length ∧ (k ++ tail).toList.take 1 ≠ ['S'] ∧
      8 ≤ (k ++ tail).toList.length ∧
      (k ++ tail).toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  rw [String.toList_append]
  have h1 : (k.toList ++ tail.toList).take 1 = k.toList.take 1 := by
    rw [List.take_append, show (1 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  have h8 : (k.toList ++ tail.toList).take 8 = k.toList.take 8 := by
    rw [List.take_append, show (8 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  refine ⟨?_, by rwa [h1], ?_, by rwa [h8]⟩ <;>
    · simp only [List.length_append]; omega

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

theorem stripDriver_prefix_safe (k : Fin 290) :
    1 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  rcases Tile.Construction.Return.LabelShape.stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, -⟩ <;>
    rw [he]
  · decide +kernel
  · rcases hs with rfl | rfl | rfl <;>
      exact prefixSafe_append rest (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem repairName_prefix_safe (k : Fin 290) :
    1 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨hpos, hS, hn1, hD⟩ := stripDriver_prefix_safe k
  have hrw : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  rw [hrw]
  exact prefixSafe_append "#side0" hpos hS hn1 hD

/-- No byte of `stripDriver (labelName k)` is the `'#'` that opens the
`#side0` needle: the label grammar's literals contain no `#`, and `stripDriver`
only replaces the leading tag or substitutes the one PRB literal. -/
theorem stripDriver_no_hash (k : Fin 290) :
    ∀ i (_ : i < (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toByteArray.size),
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toByteArray[i] ≠
        ("#side0" : String).toByteArray[0] := by
  have hhash : ("#side0" : String).toByteArray[0] = 35 := by decide +kernel
  have hnb : NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k)) :=
    Tile.Construction.Return.LabelShape.stripDriver_noHash k
  intro i hi
  rw [hhash]
  exact hnb i hi

/-- Every face label of a `repairTile?`-built family is `repairName k` for
some source index `k`. -/
theorem repairList_exists_k (L : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (L.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  intro i e l h
  have hmem : (Tile.Construction.Family.Family.ofList
      (L.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?)).gen i ∈
      (Tile.Construction.Family.Family.ofList (L.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [show Tile.Construction.Return.SourceDecomposition.repairTile? j =
      (Tile.Construction.Return.SourceDecomposition.sourceTile? j).map
          (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName)
      from rfl, Option.map_eq_some_iff] at hj
  obtain ⟨t0, _, hteq⟩ := hj
  rw [← hteq, GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk.symm⟩

theorem faceLabelsIn_restrict {F : Tile.Construction.Family.Family String} {p : F.Index → Prop}
    [DecidablePred p]
    {P : Direction 3 → String → Prop} (hF : F.FaceLabelsIn P) :
    (F.restrict p).FaceLabelsIn P := by
  intro i e l h
  exact hF i.1 e l h

theorem faceLabelsIn_union {F G : Tile.Construction.Family.Family String}
    {P : Direction 3 → String → Prop}
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn P) :
    (F.union G).FaceLabelsIn P := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- Every face label of `repair194` is `repairName k` for some source index
`k` (not sealed to `¬ XLabel`, so the fact can still be carried through one
more `.replace`/`Tile.Construction.Frames.Frozen` wrap). -/
theorem repair194_exists_k :
    Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  refine faceLabelsIn_union (faceLabelsIn_union ?_ (repairList_exists_k _))
    (repairList_exists_k _)
  exact faceLabelsIn_restrict
      (repairList_exists_k Tile.Construction.Return.RoleData.walk11Continuation)

theorem repair194_prefix (i : Tile.Construction.Return.SourceDecomposition.repair194.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l) :
    ∃ k : Fin 290, l = Tile.Construction.Return.SourceDecomposition.repairName k ∧
      1 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨k, hl⟩ := repair194_exists_k i e l h
  obtain ⟨hpos, hS, hn1, hD⟩ := repairName_prefix_safe k
  exact ⟨k, hl, hpos, hS, hn1, hD⟩

end Tile.Construction.Seed.RootedNative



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

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

/-- Every source FAN spelling lies in the `FAN0` or the `BF0` namespace. -/
theorem fan_spell_pre (g : Label) :
    Pre "c43-r1-FAN0" (spell g) ∨ Pre "c43-r1-BF0" (spell g) := by
  cases g with
  | north g =>
    left; cases g <;> (dsimp only [spell, northPortSpell, northBase]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | guide p s g => left; cases g <;> (dsimp only [spell, guidePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | excursion p s b g => left; cases g <;> (dsimp only [spell, excursionPortSpell]; try
                                              simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | resetStart p k => left; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | west p g => left; cases g <;> (dsimp only [spell, westPortSpell]; try simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | route p g => left; cases g <;> (dsimp only [spell, routePortSpell]; try
                                      simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | gateWire p k => left; (dsimp only [spell, gateWireSpell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfLaunch p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))
  | bfReaderStart p => right; (dsimp only [spell]; try simp only []); ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))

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

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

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

-- source: Tile.Construction.Family.FamNativeCentre
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

noncomputable section

/-- Faces of a source-family generator (the general form of `Race55Source.claim_face`). -/
theorem stringFamily_face (i : Tile.Construction.Race.Race55Source.Index) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen i d =
      (Tile.Construction.Race.Race55Source.nativeTile i.2
          ((Tile.Construction.Race.Race55Source.rot i.1).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (i.1, g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode) (frame : Fin 4)

end Native

end

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.TipFibreCensus
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

/-- `(r5Inventory.family (.race55 j))`'s stock is `(Tile.Construction.Frames.Frozen.family j
Race55Source.stringFamily)`'s stock, uniformly in `j` (the `j = 0` catalog shortcut and
`Tile.Construction.Frames.Frozen.stock_family_zero` agree). Stated at the stock level, not the
generator level, so it can transport a `gen i ∈ stock` fact without needing `i` itself to change
type (`r5Inventory.family (.race55 j)` only unfolds to the native source family through
several non-reducible catalog layers, which blocks a direct `change`/`rw` on `.gen i`
once `i`'s type is fixed). -/
theorem race55_stock_eq (j : Fin 4) :
    (r5Inventory.family (.race55 j)).stock =
      (Tile.Construction.Frames.Frozen.family j
          Tile.Construction.Race.Race55Source.stringFamily).stock := by
  have hfam : (r5Inventory.family (.race55 j)) =
      if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
        else Tile.Construction.Frames.Frozen.family j
                Tile.Construction.Race.Race55Source.stringFamily := rfl
  rw [hfam]
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    show Tile.Construction.Race.Race55Source.stringFamily.stock =
        (Tile.Construction.Frames.Frozen.family 0
        Tile.Construction.Race.Race55Source.stringFamily).stock
    rw [Tile.Construction.Frames.Frozen.stock_family_zero]
  · rw [if_neg hj]

/-- The RACE55 label of a typed source pair, as a closed form in `baseSpell`. -/
theorem race55_label_eq (j : Fin 4) (g : Tile.Construction.Race.Race55Source.Label) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.spell g) =
      Tile.Construction.Race.Race55Source.baseSpell g.2 ++ "#side" ++ toString g.1.val ++
          Tile.Construction.Frames.Frozen.suffix j := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  simp only [String.append_assoc]

/-- Side and frame are both pinned by the side-tagged suffix once the `BaseLabel` is
`.centre` (a finite check over the four-element rotation group). -/
theorem sideFrame_eq_of_append :
    ∀ a b c d : Fin 4,
      toString a.val ++ Tile.Construction.Frames.Frozen.suffix c = toString b.val ++
          Tile.Construction.Frames.Frozen.suffix d →
      a = b ∧ c = d := by decide

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.EdgeFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

namespace Z10BEdgeProof

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem Head.not_edge {ℓ : String} (h : Head ℓ) {L : String}
    (hL : ∃ tail, L = edgeStem ++ tail) : ℓ ≠ L := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  obtain ⟨tail, rfl⟩ := hL
  intro heq
  rw [heq, String.toList_append, List.getElem?_append_left hk] at hc
  exact hne hc.symm

/-- Appending side, frame, mode, or other suffixes preserves the same witness. -/
theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, c, hk, hc, hne⟩ := h
  refine ⟨k, c, hk, ?_, hne⟩
  rw [String.toList_append,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_of (ℓ : String) (k : Nat) (hk : k < edgeStem.toList.length)
    (hkn : ℓ.toList[k]? ≠ none)
    (hkd : ℓ.toList[k]? ≠ edgeStem.toList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, c, hk, hc, fun heq => hkd (hc.trans heq)⟩

/-- The edge stem has `e` at zero-based character position seven. -/
theorem head7 (ℓ : String) (h7n : ℓ.toList[7]? ≠ none)
    (h7 : ℓ.toList[7]? ≠ some 'e') : Head ℓ :=
  head_of ℓ 7 (by decide) h7n
    (by rw [show edgeStem.toList[7]? = some 'e' by decide]; exact h7)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BEdgeProof

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Race.ApexEdgeFibre
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Tile.Construction.Race.ApexEdgeSep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A character absent from both prefixes separates them. -/
theorem sep_inj {c : Char} :
    ∀ {l₁ l₂ r₁ r₂ : List Char}, c ∉ l₁ → c ∉ l₂ → l₁ ++ c :: r₁ = l₂ ++ c :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l₂, _, _, _, h₂, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | a :: l₁, [], _, _, h₁, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₁
  | a :: l₁, b :: l₂, r₁, r₂, h₁, h₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      obtain ⟨h3, h4⟩ := sep_inj (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) hrest
      exact ⟨by rw [hab, h3], h4⟩

/-- `']'` is not a decimal digit of any number. -/
theorem rbrack_not_mem (k : ℕ) : ']' ∉ Nat.toDigits 10 k := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

/-- Decimal digit lists determine the number. -/
theorem toDigits_inj {k k' : ℕ} (h : Nat.toDigits 10 k = Nat.toDigits 10 k') : k = k' := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa only [Nat.ofDigitChars_ten_toDigits] using this

/-- **The bracket separator, list form.** -/
theorem repr_bracket_inj {k k' : ℕ} {r r' : List Char}
    (h : (toString k).toList ++ ']' :: r = (toString k').toList ++ ']' :: r') :
    k = k' ∧ r = r' := by
  have e : ∀ n : ℕ, (toString n).toList = Nat.toDigits 10 n := fun n => Nat.toList_repr
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := sep_inj (rbrack_not_mem k) (rbrack_not_mem k') h
  exact ⟨toDigits_inj h1, h2⟩

/-- **The bracket separator, string form**: `a ++ toString k ++ "]" ++ r = a ++ toString k' ++
"]" ++ r'` gives `k = k'` and `r = r'`. -/
theorem repr_bracket_inj_string {a r r' : String} {k k' : ℕ}
    (h : a ++ (toString k ++ ("]" ++ r)) = a ++ (toString k' ++ ("]" ++ r'))) :
    k = k' ∧ r = r' := by
  rw [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have hb : ("]" : String).toList = [']'] := rfl
  rw [hb, List.singleton_append, List.singleton_append] at hl
  obtain ⟨h1, h2⟩ := repr_bracket_inj hl
  exact ⟨h1, String.toList_inj.mp h2⟩

end Tile.Construction.Race.ApexEdgeSep

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.FamNativeCentre.Z10BEdgeProof (Head Head.append Head.not_edge head7)

theorem noStartIn_retBody' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "ret[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "ret[".utf8ByteSize = 4 := by decide +kernel
  have hq' : q < 4 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem noStartIn_seedLink' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "seed-link" "c43-r1-RET:" := by
  intro q hq
  have hsize : "seed-link".utf8ByteSize = 9 := by decide +kernel
  have hq' : q < 9 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem noStartIn_centreBody' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "R5-centre-port[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "R5-centre-port[".utf8ByteSize = 15 := by decide +kernel
  have hq' : q < 15 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    first | exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩
          | exact ⟨1, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ret_ne_prb' (tail : String) :
    "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 9) he
  simp only [String.toList_append] at hh
  rw [List.take_append_of_le_length (by decide)] at hh
  exact absurd hh (by decide +kernel)

theorem strip_ret_keep' (p tail : String)
    (hn : Tile.Construction.Return.RetReplacePrefix.NoStartIn p "c43-r1-RET:") :
    ∃ rest, Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (p ++ tail)) =
      "c43-r1-" ++ (p ++ rest) := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb' (p ++ tail))]
  exact Tile.Construction.Return.RetReplacePrefix.replace_hit_keep "c43-r1-RET:" p tail "c43-r1-"
    (by decide +kernel) hn

/-- Every raw RET spelling has a separating head (character 7 is `R` or `P`). -/
theorem labelName_head (k : Fin 290) : Head (Tile.Construction.Return.RoleData.labelName k) := by
  show Head (Tile.Construction.Return.Source.SourceLabel.spell
      (Tile.Construction.Return.RoleData.decode k))
  cases Tile.Construction.Return.RoleData.decode k with
  | prbClimb => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; (open Tile.Checker.TreeStock in (
                                                                                   first
                                                                                       | (apply head7 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head12 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head0 <;> (simp [String.toList_append]; done))))
  | retWire body => exact (show Head "c43-r1-RET:" by (open Tile.Checker.TreeStock in (
                                                          first
                                                              | (apply head7 <;> (simp [String.toList_append]; done))
                                                              | (apply head12 <;> (simp [String.toList_append]; done))
                                                              | (apply head0 <;> (simp [String.toList_append]; done))))).append _
  | seedLink => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; (open Tile.Checker.TreeStock in (
                                                                                   first
                                                                                       | (apply head7 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head12 <;> (simp [String.toList_append]; done))
                                                                                       | (apply head0 <;> (simp [String.toList_append]; done))))
  | centre => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; (open Tile.Checker.TreeStock in (
                                                                                 first
                                                                                     | (apply head7 <;> (simp [String.toList_append]; done))
                                                                                     | (apply head12 <;> (simp [String.toList_append]; done))
                                                                                     | (apply head0 <;> (simp [String.toList_append]; done))))

/-- Every stripped RET spelling has a separating head (stripped character 7 is `w`, `r`, `s`
or `R`). -/
theorem strip_head (k : Fin 290) :
    Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  show Head (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.Source.SourceLabel.spell
      (Tile.Construction.Return.RoleData.decode k)))
  cases Tile.Construction.Return.RoleData.decode k with
  | prbClimb =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        "c43-r1-PRB:win-climb[in]")
    simp only [Tile.Construction.Return.SourceDecomposition.stripDriver, if_true]
    (open Tile.Checker.TreeStock in (
        first
            | (apply head7 <;> (simp [String.toList_append]; done))
            | (apply head12 <;> (simp [String.toList_append]; done))
            | (apply head0 <;> (simp [String.toList_append]; done))))
  | retWire body =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "ret[" (body ++ "]") noStartIn_retBody'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "ret[") by (open Tile.Checker.TreeStock in (
                                                  first
                                                      | (apply head7 <;> (simp [String.toList_append]; done))
                                                      | (apply head12 <;> (simp [String.toList_append]; done))
                                                      | (apply head0 <;> (simp [String.toList_append]; done))))).append rest
  | seedLink =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("seed-link" ++ "")))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "seed-link" "" noStartIn_seedLink'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "seed-link") by (open Tile.Checker.TreeStock in (
                                                       first
                                                           | (apply head7 <;> (simp [String.toList_append]; done))
                                                           | (apply head12 <;> (simp [String.toList_append]; done))
                                                           | (apply head0 <;> (simp [String.toList_append]; done))))).append rest
  | centre =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("R5-centre-port[" ++ "]")))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "R5-centre-port[" "]" noStartIn_centreBody'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "R5-centre-port[") by (open Tile.Checker.TreeStock in (
                                                             first
                                                                 | (apply head7 <;> (simp [String.toList_append]; done))
                                                                 | (apply head12 <;> (simp [String.toList_append]; done))
                                                                 | (apply head0 <;> (simp [String.toList_append]; done))))).append rest

set_option backward.isDefEq.respectTransparency false in
theorem base_edgeHead (i : Tile.Construction.Return.SourceDecomposition.base.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Return.SourceDecomposition.base.gen i e = some l) : Head l := by
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    exact labelName_head k
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    obtain ⟨k, hl⟩ := repair194_exists_k i e l h
    rw [hl]
    exact (strip_head k).append "#side0"

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_edgeHead (side : Fin 4)
    (i : (Tile.Construction.Return.Side.sideBase side).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Return.Side.sideBase side).gen i e =
        some l) :
    Head l := by
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k1', hk1', hl⟩ := h
  obtain ⟨k, hkeq, _, _, _, _⟩ := repair194_prefix i _ k1' hk1'
  have hno := stripDriver_no_hash k
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString side.val) (by decide) hno
  have hl' : l = Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k) ++ tail' := by
    rw [← hl]
    unfold Tile.Construction.Return.Side.sideLabel
    rw [hkeq, hsplit, htail']
  rw [hl']
  exact (strip_head k).append tail'

section Stem

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

theorem edge_take (n : Nat) (hn : n ≤ edgeStem.toList.length) :
    L.toList.take n = edgeStem.toList.take n := by
  obtain ⟨tail, rfl⟩ := hL
  rw [String.toList_append, List.take_append_of_le_length hn]

/-- **The one argument**: a label equal to a literal stem followed by anything is not `L`,
provided the stem and `edgeStem` disagree within their shared first `n` characters. -/
theorem false_of_edge_prefix {pfx rest : String} (hℓ : L = pfx ++ rest)
    (n : Nat) (hn1 : n ≤ pfx.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : pfx.toList.take n ≠ edgeStem.toList.take n) : False := by
  apply hD
  have h1 : L.toList.take n = pfx.toList.take n := by
    rw [hℓ, String.toList_append, List.take_append_of_le_length hn1]
  rw [← h1, edge_take hL n hn2]

theorem false_of_edge_literal {ℓ : String} (hℓ : L = ℓ)
    (n : Nat) (hn1 : n ≤ ℓ.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : ℓ.toList.take n ≠ edgeStem.toList.take n) : False :=
  false_of_edge_prefix hL (rest := "") (by rw [hℓ, String.append_empty]) n hn1 hn2 hD

theorem seed_edgeFree {i e} (hd : e ≠ Tile.Construction.Seed.Closure.up)
    (h : (r5Inventory.family .seed).gen i e = some L) : False := by
  have hu : (r5Inventory.family Fam.seed).gen i ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hseed := seed_side _ hu e _ h hd
  have hhead := seedLabel_head _ hseed
  rw [edge_take hL 1 (by decide)] at hhead
  exact absurd hhead (by decide)

theorem drp_edgeFree (j : Fin 4) {i e} (hd : e ≠ Tile.Construction.Seed.Closure.up)
    (h : (r5Inventory.family (.drp j)).gen i e = some L) : False := by
  have hu : (r5Inventory.family (.drp j)).gen i ∈ (r5Inventory.family (.drp j)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨out, hout⟩ := drp_side j _ hu e _ h hd
  exact false_of_edge_prefix hL hout 8 (by decide) (by decide) (by decide)

theorem bgate_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.bgate j)).gen i e = some (L)) : False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e _ h with hl | hl
  · exact false_of_edge_prefix hL hl 9 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
            Tile.Construction.Frames.Frozen.suffix j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

theorem bgateSide_edgeFree (side outer : Fin 4) {i e}
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some (L)) :
    False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e _ h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : L = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix
            outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      rw [hsplit]
      simp only [String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · rcases hl with hl | hl
    · refine false_of_edge_prefix hL (pfx := "c43-r1-RET:ret[D,gate]") hl 9 (by decide)
        (by decide) (by decide)
    · have hl' : L = "c43-r1-BF" ++
          (toString (Tile.Construction.Frames.FrozenBgate.bfIndex
              (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer)) ++
            (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
              Tile.Construction.Frames.Frozen.suffix
                  (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer))) := by
        rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
            Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
      exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

theorem cdprime_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.cdprime j)).gen i e = some (L)) : False := by
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some (L) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some s0 =>
    have hl : Tile.Construction.Frames.Frozen.label j s0 = L := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s0 at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _
        s0 hs
    obtain ⟨rest, hrest⟩ := cdprime_base_prefix p
    have hl' : L = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 9 (by decide) (by decide) (by decide)

theorem leg_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.leg j)).gen i e = some (L)) : False := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    change Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some (L) at h
    obtain ⟨rest, hrest⟩ := legFamily_prefix i e _ h
    exact false_of_edge_prefix hL hrest 5 (by decide) (by decide) (by decide)
  · have hfam : (r5Inventory.family (.leg j)) = Tile.Construction.Frames.FrozenFamilies.frame .leg
      j := by
      change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily else
                                  Tile.Construction.Frames.FrozenFamilies.frame .leg j) =
        Tile.Construction.Frames.FrozenFamilies.frame .leg j
      rw [if_neg hj]
    have hmem : (r5Inventory.family (.leg j)).gen i ∈
        (Tile.Construction.Frames.FrozenFamilies.frame .leg j).stock := by
      rw [← congrArg Tile.Construction.Family.Family.stock hfam]; exact
          Tile.Construction.Family.Family.gen_mem_stock _ i
    obtain ⟨i0, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
    rw [← hi0] at h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i0) e = some (L) at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i0
        ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some s0 =>
      have hl : Tile.Construction.Frames.Frozen.label j s0 = L := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := legFamily_prefix i0 _ s0 hs
      have hl' : L = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      exact false_of_edge_prefix hL hl' 5 (by decide) (by decide) (by decide)

theorem q6d_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6d j)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : L = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc]
      try rfl
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc]
      try rfl
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

theorem q6eStitch_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6eStitch j)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e _ h
  rcases q6eStitch_source_prefix _ s0 hs with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · have hl' : L = "c43-r1-r" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-Q" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem fup_edgeFree (side : Fin 4) {i e}
    (h : (r5Inventory.family (.fup side)).gen i e = some (L)) : False := by
  change (Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame
      side)
      (Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)))).gen i e =
    some (L) at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := fup_labelName_prefix side k
  have hl' : L =
      "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
          (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

theorem originGate_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originGate j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.gate j).gen i e = some (L) at h
  have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈
      (Tile.Construction.Family.OriginE.gate j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.gate j).gen i =
      Tile.Construction.Family.OriginE.gateTile j := by
    simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  fin_cases j <;>
    (simp only [Tile.Construction.Family.OriginE.gateTile, Tile.Construction.Family.OriginE.mk] at h
     split_ifs at h <;>
       simp only [reduceCtorEq, Option.some.injEq] at h <;>
       exact false_of_edge_literal hL h.symm 9 (by decide) (by decide) (by decide))

theorem originSeal_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originSeal j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.sealFamily j).gen i e = some (L) at h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hs0
  split_ifs at hs0 <;> simp only [reduceCtorEq, Option.some.injEq] at hs0 <;> subst hs0
  · have hl' : L = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L =
        "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originProbeRace j)).gen i e = some (L)) :
    False := by
  change (Tile.Construction.Family.OriginE.probeRace j).gen i e = some (L) at h
  have hstock_eq : (Tile.Construction.Family.OriginE.probeRace j).stock =
      (Tile.Construction.Family.OriginE.taggedFamily.map
          (Tile.Construction.Family.OriginE.rotate j)).stock :=
    congrArg Tile.Construction.Family.Family.stock (Tile.Construction.Family.OriginE.probeRace_eq j)
  have hmem : (Tile.Construction.Family.OriginE.probeRace j).gen i ∈
      (Tile.Construction.Family.OriginE.taggedFamily.map
          (Tile.Construction.Family.OriginE.rotate j)).stock := by
    rw [← hstock_eq]; exact Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi'] at h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hs0
  obtain ⟨s1, _, hs1⟩ := hs0
  have hl' : L =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originRetCd j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.retCd j).gen i e = some (L) at h
  have hmem : (Tile.Construction.Family.OriginE.retCd j).gen i ∈
      (Tile.Construction.Family.OriginE.retCd j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [congrArg Tile.Construction.Family.Family.stock (Tile.Construction.Family.OriginE.retCd_eq j)]
      at hmem
  obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi'] at h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hs0
  obtain ⟨s1, _, hs1⟩ := hs0
  have hl' : L =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

omit hL in
theorem fan_labelName_edgeStem (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    ∃ pfx rest, Tile.Construction.Passes.Fan.String.labelName side g = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : Tile.Construction.Passes.Fan.Spelling.spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide

theorem fan_edgeFree (side : Fin 4) {i e}
    (h : (r5Inventory.family (.fan side)).gen i e = some (L)) : False := by
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some (L) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s0 at hs0
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs0
  obtain ⟨pfx, rest, hpr, hlen, hD⟩ := fan_labelName_edgeStem side g
  have hl' : L = pfx ++
      (rest ++
          Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame
          side)) := by
    rw [← hl, ← hg, Tile.Construction.Frames.Frozen.label, hpr, String.append_assoc]
  exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD

omit hL in
open Tile.Construction.Family.SelectSpelling in
theorem cbp_sideSpell_edgeStem (d : Fin 4) (x : String) (hx : CBPNative x) :
    ∃ pfx rest, sideSpell d x = pfx ++ rest ∧ 8 ≤ pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · obtain ⟨t1, h1⟩ := replace_keep (cbpLft false) "" "BF0" ("BF" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    simp only [String.append_empty] at h1
    rw [h1]
    obtain ⟨t2, h2⟩ := replace_keep (cbpLft false) t1 "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    rw [h2]
    exact ⟨cbpLft false, t2, rfl, by unfold cbpLft; decide, by unfold cbpLft; decide⟩
  · obtain ⟨t1, h1⟩ := replace_keep (cbpLft true) "" "BF0" ("BF" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    simp only [String.append_empty] at h1
    rw [h1]
    obtain ⟨t2, h2⟩ := replace_keep (cbpLft true) t1 "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    rw [h2]
    exact ⟨cbpLft true, t2, rfl, by unfold cbpLft; decide, by unfold cbpLft; decide⟩

omit hL in
theorem cbp_invalid_edgeStem (d : Fin 4) (n : Nat) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.sideSpell d
        ("~CBP-invalid:" ++ toString n) = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide

omit hL in
theorem cbp_spell_edgeStem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.spell d l = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  cases h : Tile.Construction.Family.SelectSpelling.nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_edgeStem d l.2.1
  | some x => exact cbp_sideSpell_edgeStem d x (cbp_native_class hcb l.1 l.2 x h)

omit hL in
theorem cbp_route_edgeStem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    ∃ pfx rest, Tile.Construction.Family.SelectKeyedRoute.spell d parity key p = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  have hMergeFUP : ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" := by decide
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    cases key with
    | align =>
      refine ⟨"c43-r1-BF", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeBF]
      simp [String.append_assoc]
    | pace =>
      refine ⟨"c43-r1-BF", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeBF]
      simp [String.append_assoc]
    | fup =>
      refine ⟨"c43-r1-FUP", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeFUP]
      simp [String.append_assoc]
    | bterm =>
      refine ⟨"c43-r1-north[north17[base,lo[",
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp [String.append_assoc, htoString]
  · refine ⟨"c43-r1-BF",
        toString d.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key, ?_, by decide, by decide⟩
    cases p with
    | launch => exact absurd rfl hp
    | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
            [String.append_assoc, htoString]

theorem cbp_edgeFree (hcb : CBPCodebookNamespaced) (side : Fin 4) {i e}
    (h : (r5Inventory.family (.cbp side)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e _ h
  have hl2 : L = s0 ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) := by
    rw [← hl, Tile.Construction.Frames.Frozen.label]
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_spell_edgeStem hcb side g
    rw [hpr] at hl2
    have hl' : L = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_route_edgeStem side parity key p
    rw [hpr] at hl2
    have hl' : L = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD

set_option backward.isDefEq.respectTransparency false in
theorem ret_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.ret j)).gen i e = some L) : False := by
  change
      (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Return.SourceDecomposition.base).gen i e = some L at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  exact ((base_edgeHead _ _ k hk).append (Tile.Construction.Frames.Frozen.suffix j)).not_edge hL
    (by rw [← hl, Tile.Construction.Frames.Frozen.label])

set_option backward.isDefEq.respectTransparency false in
theorem retSide_edgeFree (side : Fin 3) (j : Fin 4) {i e}
    (h : (r5Inventory.family (.retSide side j)).gen i e = some L) : False := by
  change (Tile.Construction.Frames.Frozen.family j
      (Tile.Construction.Return.Side.sideBase (Tile.Construction.Return.Side.sideOfId side))).gen i
          e =
    some L at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨s1, hs1, hl⟩ := h
  exact ((sideBase_edgeHead (Tile.Construction.Return.Side.sideOfId side) _ _ s1 hs1).append
    (Tile.Construction.Frames.Frozen.suffix j)).not_edge hL
        (by rw [← hl, Tile.Construction.Frames.Frozen.label])

end Stem

section Q6E

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

set_option linter.unusedVariables false in
/-- **`.q6e` carries no bridge-edge label**, every frame.  The installed family is the
structural `Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j`, whose face labels begin with a
stem of `Tile.Construction.Prefix.EvenSourceLabels.stemsC`; every stem is prefix-incomparable with
`edgeStem`.  The codebook argument `hq6e` of the former literal family is no longer read. -/
theorem q6e_edgeFree (hq6e : Q6ECodebookEdgeFree) (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6e j)).gen i e = some L) : False := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some L at h
  apply Tile.Construction.Prefix.EvenSourceLabels.not_prefix_of_incomp (q := edgeStem.toList)
      (by decide)
    (Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e L h)
  obtain ⟨tail, rfl⟩ := hL
  rw [String.toList_append]
  exact List.prefix_append _ _

end Q6E

section Race

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile parityName)

theorem rlab_eq (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args = "c43-r1-" ++ fam ++ "[" ++
        (String.intercalate "," args ++ "]") := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- The base spelling of a bridge edge, after the stem. -/
theorem baseSpell_apexEdge (p : Bool) (k : Fin 54) :
    Tile.Construction.Race.Race55Source.baseSpell (.apexEdge p k) =
      edgeStem ++ (parityName p ++ ("," ++ (toString k.val ++ "]"))) := by
  simp only [Tile.Construction.Race.Race55Source.baseSpell, rlab_eq, String.intercalate_cons_cons,
    String.intercalate_singleton, edgeStem]
  simp only [String.append_assoc]
  rfl

/-- A literal stem for `baseSpell bLabel`, carried through the side/frame suffix, excludes it. -/
theorem false_of_baseSpell_edge {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    {STEM rest L : String}
    (hL : ∃ tail, L = edgeStem ++ tail) {i1 j : Fin 4}
    (hstem : Tile.Construction.Race.Race55Source.baseSpell bLabel = STEM ++ rest)
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j = L)
    (n : Nat) (hn1 : n ≤ STEM.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : STEM.toList.take n ≠ edgeStem.toList.take n) : False := by
  have hl' : L = STEM ++ (rest ++ "#side" ++ toString i1.val ++
      Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← heq, hstem]; simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' n hn1 hn2 hD

/-- **Only an `apexEdge` base label can spell a bridge-edge label.** -/
theorem race55_bLabel_edge {L : String} (hL : ∃ tail, L = edgeStem ++ tail) {i1 j : Fin 4}
    {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j = L) :
    ∃ p k, bLabel = .apexEdge p k := by
  cases bLabel with
  | apexEdge p k => exact ⟨p, k, rfl⟩
  | guideFork p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "guide-fork" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | resetTerminal p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "reset-start" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | launchNorth p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "north" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | centre =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "R5-centre-port" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | climb =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "win-climb" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | startEdge k =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact rlab_eq _ _) heq 9
      (by decide) (by decide) (by decide)
  | aEntry =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | ainEdge0 =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact rlab_eq _ _) heq 9
      (by decide) (by decide) (by decide)

theorem aOut_ne_opposite (k : Fin 55) : (aOut k).opposite ≠ aOut k := by
  unfold aOut; split_ifs <;> decide

/-- **The only RACE55 port with `apexEdge par k` on `(aOut k).opposite` is `apex (k+1)`'s
input.** -/
theorem port_pin {r : Tile.Construction.Race.Race55Source.Role} {par : Bool} {k : ℕ}
    (hk : k + 1 < 55)
    (h : nativeTile r (aOut ⟨k, by omega⟩).opposite = some (.apexEdge par ⟨k, by omega⟩)) :
    r = .apex par ⟨k + 1, hk⟩ := by
  have hP := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  generalize hd : (aOut ⟨k, by omega⟩).opposite = d at hP
  generalize hg : (Tile.Construction.Race.Race55Source.BaseLabel.apexEdge par ⟨k, by omega⟩) =
      g at hP
  cases hP with
  | forkGuide p => cases hg
  | forkReset p => cases hg
  | forkLaunch p => cases hg
  | claimIn => cases hg
  | claimOut => cases hg
  | ainIn => cases hg
  | ainOut => cases hg
  | startIn k'' =>
    exfalso; unfold Tile.Construction.Race.Race55Source.sInLabel at hg; split at hg <;> cases hg
  | startOut k'' =>
    exfalso; unfold Tile.Construction.Race.Race55Source.sOutLabel at hg; split at hg <;> cases hg
  | apexIn p k'' =>
    unfold aInLabel at hg
    split at hg
    · cases hg
    · injection hg with h1 h2
      have hv : k''.val = k + 1 := by
        have := congrArg Fin.val h2
        simp at this
        omega
      rw [← h1, show k'' = ⟨k + 1, hk⟩ from Fin.ext hv]
  | apexOut p k'' =>
    exfalso
    unfold aOutLabel at hg
    split at hg
    · cases hg
    · injection hg with h1 h2
      have hkk : k'' = ⟨k, by omega⟩ := Fin.ext (by have :=
                                                      congrArg Fin.val h2; simpa using this.symm)
      rw [hkk] at hd
      exact aOut_ne_opposite _ hd

end Race

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem theta_opposite : ∀ (j s : Fin 4) (d : Direction 3),
    theta j s d.opposite = (theta j s d).opposite := by
  decide

theorem raceLabel_eq (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ "#side" ++ toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j :=
  Tile.Construction.Family.FamNativeCentre.race55_label_eq j (s, b)

theorem raceLabel_eq' (j s : Fin 4) (b : BaseLabel) :
    raceLabel j s b =
      Race55Source.baseSpell b ++ ("#side" ++ (toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j)) := by
  rw [raceLabel_eq]
  simp only [String.append_assoc]

end Tile.Construction.Race.Labels



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem q6eCodebookEdgeFree : Tile.Construction.Family.FamNativeCentre.Q6ECodebookEdgeFree :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookEdgeFree

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Race.ApexFibre
section

set_option autoImplicit false

namespace Tile.Construction.Race.ApexFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile aIn aOut aInLabel aOutLabel parityName)

open Tile.Construction.Family.FamNativeCentre

open Tile.Construction.Race.Labels

theorem raceEdge_split (j s : Fin 4) (par : Bool) (k : Fin 54) :
    raceLabel j s (.apexEdge par k) =
      edgeStem ++ (parityName par ++ ("," ++ (toString k.val ++ ("]" ++
        ("#side" ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix j)))))) := by
  rw [raceLabel_eq', baseSpell_apexEdge]
  simp only [String.append_assoc]

theorem raceEdge_stem (j s : Fin 4) (par : Bool) (k : Fin 54) :
    ∃ tail, raceLabel j s (.apexEdge par k) = edgeStem ++ tail :=
  ⟨_, raceEdge_split j s par k⟩

/-- **Pinning parity, index, side and frame** from a spelled bridge edge, any frame. -/
theorem apexEdge_pin_frame {s i1 j j' : Fin 4} {par p' : Bool} {k k' : Fin 54}
    (heq : Race55Source.baseSpell (.apexEdge p' k') ++ "#side" ++ toString i1.val ++
      Tile.Construction.Frames.Frozen.suffix j' = raceLabel j s (.apexEdge par k)) :
    p' = par ∧ k' = k ∧ i1 = s ∧ j' = j := by
  rw [raceEdge_split, baseSpell_apexEdge] at heq
  simp only [String.append_assoc] at heq
  rw [String.append_right_inj] at heq
  have hp : p' = par := by
    cases p' <;> cases par
    · rfl
    · exfalso
      have := congrArg (fun x : String => x.toList.head?) heq
      simp [parityName] at this
    · exfalso
      have := congrArg (fun x : String => x.toList.head?) heq
      simp [parityName] at this
    · rfl
  subst hp
  rw [String.append_right_inj, String.append_right_inj] at heq
  have heq' : ("" : String) ++ (toString k'.val ++ ("]" ++ ("#side" ++
      (toString i1.val ++ Tile.Construction.Frames.Frozen.suffix j')))) =
      "" ++ (toString k.val ++ ("]" ++ ("#side" ++ (toString s.val ++
          Tile.Construction.Frames.Frozen.suffix j)))) := by
    simpa only [String.empty_append] using heq
  obtain ⟨hk', hrest⟩ := Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string heq'
  rw [String.append_right_inj] at hrest
  obtain ⟨his, hj⟩ := sideFrame_eq_of_append i1 s j' j hrest
  exact ⟨rfl, Fin.ext hk', his, hj⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The RACE55 pin, any outer frame**: a RACE55 face carrying the bridge-edge label of
`apex k` (side `s`, frame `j`) on the face meeting its output is `apex (k+1)` of the same side
and frame. -/
theorem race55_edge_pins_frame {j s j' : Fin 4} {par : Bool} {k : ℕ} (hk : k + 1 < 55) {i}
    (h : (r5Inventory.family (.race55 j')).gen i (theta j s (aOut ⟨k, by omega⟩)).opposite =
      some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) :
    (r5Inventory.family (.race55 j')).gen i = raceTile j s (.apex par ⟨k + 1, hk⟩) := by
  have hmem : (r5Inventory.family (.race55 j')).gen i ∈
      (Tile.Construction.Frames.Frozen.family j' Race55Source.stringFamily).stock := by
    rw [← race55_stock_eq]; exact Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨i0, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi0] at h ⊢
  change Tile.Construction.Frames.Frozen.tile j' (Race55Source.stringFamily.gen i0) _ = _ at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hlab⟩ := Option.map_eq_some_iff.mp h
  rw [stringFamily_face i0] at hs0
  obtain ⟨bLabel, hb, hspell⟩ := Option.map_eq_some_iff.mp hs0
  have heq : Race55Source.baseSpell bLabel ++ "#side" ++ toString i0.1.val ++
      Tile.Construction.Frames.Frozen.suffix j' = raceLabel j s (.apexEdge par ⟨k, by omega⟩) := by
    rw [← race55_label_eq j' (i0.1, bLabel), hspell, hlab]
  obtain ⟨p', k', rfl⟩ := race55_bLabel_edge (raceEdge_stem j s par ⟨k, by omega⟩) heq
  obtain ⟨hp, hkk, his, hjf⟩ := apexEdge_pin_frame heq
  subst hp
  subst hkk
  have hlocal : (Race55Source.rot i0.1).symm ((Race55Source.rot j').symm
      (theta j s (aOut ⟨k, by omega⟩)).opposite) = (aOut ⟨k, by omega⟩).opposite := by
    rw [his, hjf, ← theta_opposite]
    unfold theta
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hlocal] at hb
  have hr := port_pin hk hb
  have hi0eq : i0 = (s, .apex _ ⟨k + 1, hk⟩) := Prod.ext his hr
  show Tile.Construction.Frames.Frozen.tile j' (Race55Source.stringFamily.gen i0) = _
  rw [hi0eq, hjf]
  rfl

theorem edge_face_ne_up : ∀ (j s : Fin 4) (k : Fin 55),
    (theta j s (aOut k)).opposite ≠ Tile.Construction.Seed.Closure.up := by
  intro j s k
  unfold aOut
  split_ifs <;> revert j s <;> decide

set_option linter.constructorNameAsVariable false in
/-- **The bridge-edge receiver fibre in U0, every frame, side, parity and edge.** -/
theorem apexEdge_U0_proof (j s : Fin 4) (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    r5Inventory.fibre (theta j s (aOut ⟨k, by omega⟩)).opposite
        (some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) ⊆
      {raceTile j s (.apex par ⟨k + 1, hk⟩)} := by
  intro t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Tile.Construction.Family.Inventory.mem_stock_iff_gen] at ht1
  obtain ⟨f, i, hi⟩ := ht1
  rw [← hi] at ht2
  rw [Finset.mem_singleton, ← hi]
  have hL := raceEdge_stem j s par ⟨k, by omega⟩
  have hd := edge_face_ne_up j s ⟨k, by omega⟩
  have hq6e := Tile.Construction.Family.CodebookPremisesProved.q6eCodebookEdgeFree
  have hcb := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
  cases f with
  | bgate j0 => exact absurd ht2 (bgate_edgeFree (hL := hL) j0)
  | bgateSide side outer => exact absurd ht2 (bgateSide_edgeFree (hL := hL) side outer)
  | cbp side => exact absurd ht2 (cbp_edgeFree (hL := hL) hcb side)
  | cdprime j0 => exact absurd ht2 (cdprime_edgeFree (hL := hL) j0)
  | drp j0 => exact absurd ht2 (drp_edgeFree (hL := hL) j0 hd)
  | f j0 => exact absurd ht2 (fEdgeFree_proof j0 i _ _ hL)
  | fan side => exact absurd ht2 (fan_edgeFree (hL := hL) side)
  | fup side => exact absurd ht2 (fup_edgeFree (hL := hL) side)
  | leg j0 => exact absurd ht2 (leg_edgeFree (hL := hL) j0)
  | originGate j0 => exact absurd ht2 (originGate_edgeFree (hL := hL) j0)
  | originProbeRace j0 => exact absurd ht2 (originProbeRace_edgeFree (hL := hL) j0)
  | originRetCd j0 => exact absurd ht2 (originRetCd_edgeFree (hL := hL) j0)
  | originSeal j0 => exact absurd ht2 (originSeal_edgeFree (hL := hL) j0)
  | q6d j0 => exact absurd ht2 (q6d_edgeFree (hL := hL) j0)
  | q6eStitch j0 => exact absurd ht2 (q6eStitch_edgeFree (hL := hL) j0)
  | q6e j0 => exact absurd ht2 (q6e_edgeFree (hL := hL) hq6e j0)
  | race55 j0 => exact race55_edge_pins_frame hk ht2
  | ret j0 => exact absurd ht2 (ret_edgeFree (hL := hL) j0)
  | retSide side j0 => exact absurd ht2 (retSide_edgeFree (hL := hL) side j0)
  | seed => exact absurd ht2 (seed_edgeFree (hL := hL) hd)
  | z10b j0 => exact absurd ht2 (z10bEdgeFree_proof j0 i _ _ hL)

end Tile.Construction.Race.ApexFibre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Race in
open Tile.Construction.Race.ApexFibre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile aIn aOut aInLabel aOutLabel parityName) in
open Tile.Construction.Family.FamNativeCentre in
open Tile.Construction.Race.Labels in
theorem solution :
    ∀ (j s : Fin 4) (par : Bool) (k : ℕ) (hk : k + 1 < 55),
    r5Inventory.fibre (theta j s (aOut ⟨k, by omega⟩)).opposite
        (some (raceLabel j s (.apexEdge par ⟨k, by omega⟩))) ⊆
      {raceTile j s (.apex par ⟨k + 1, hk⟩)} :=
  @Tile.Construction.Race.ApexFibre.apexEdge_U0_proof
end
