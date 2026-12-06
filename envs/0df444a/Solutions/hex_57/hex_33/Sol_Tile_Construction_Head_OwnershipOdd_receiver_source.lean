-- Prove2me | solution 1 for Tile.Construction.Head.OwnershipOdd.receiver_source
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T20:16:59.3093+00:00
-- url     : https://prove2.me/submissions/776831b0-17c1-45b7-b325-c127fad97054

import Theorems.hex_9e.hex_a6.Thm_Tile_Construction_Family_OwnedFamF_f_free
import Theorems.hex_39.hex_1a.Thm_Tile_Construction_Head_OwnershipOdd_owned_z10b
import Theorems.hex_5a.hex_83.Thm_Tile_Construction_Family_OwnedFamAssembly_owned_odd_of_parts
import Theorems.hex_ca.hex_71.Thm_Tile_Construction_Prefix_PrefixeTypedOwned_famOwned_q6e
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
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
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Batteries.Data.Fin.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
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
import Mathlib.Data.Finset.SDiff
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
import Lean
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Elab.Tactic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label under a head of the string list `H` (the unfolded
`Tile.Construction.Family.OwnedCore.HeadIn H ℓ`) is under a character list of `HL`. -/
theorem headInL_of_mem {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {ℓ : String} (h : ∃ s ∈ H, s.toList <+: ℓ.toList) :
    HeadInL HL ℓ := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s.toList, mem_of_map hH hs, hp⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The character lists of a head list with one more head in front. -/
theorem map_cons_toList {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (s : String) :
    (s :: H).map String.toList = s.toList :: HL := by
  rw [List.map_cons, hH]

end Tile.Construction.Prefix.NorthStationHeads



end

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

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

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

-- source: Tile.Construction.Labels.LabelOwnershipR1DRP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1DRP

open Tile.ATAM Tile.Geometry

/-- Every generator of the D1 base family is a retained source role or its
single repaired head. This bridges the constructor sum to the source grammar. -/
theorem base_sound : Tile.Construction.Labels.DRPString.base.FaceLabelsIn sourceAllows := by
  intro i e s hs
  rcases i with ⟨r, hr⟩ | h
  · change Tile.Construction.Labels.DRPString.rawGen r e = some s at hs
    exact Or.inl ⟨r, hr, hs⟩
  · have hh : h.val = Tile.Construction.Labels.DRPString.repairedHead := by
      have hm := h.property
      change h.val ∈ ([Tile.Construction.Labels.DRPString.repairedHead] :
        List (Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String)).toFinset at hm
      simpa only [List.mem_toFinset, List.mem_singleton] using hm
    change h.val e = some s at hs
    exact Or.inr (hh ▸ hs)

/-- The source grammar remains sound after rotation and frame suffixing. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j) := by
  intro i e l hl
  change (Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at hl
  cases he : Tile.Construction.Labels.DRPString.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [he] at hl
  | some s =>
    refine ⟨s, base_sound i _ s he, ?_⟩
    simpa [he] using hl

/-- The installed DRP entry is exactly the source-shaped D1 family in every
physical frame. This is the registry's DRP soundness component. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)).FaceLabelsIn (allows j) := by
  change (Tile.Construction.Labels.DRPString.frame j).FaceLabelsIn (allows j)
  exact sound j

end Tile.Construction.Labels.LabelOwnershipR1DRP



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

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.ClosureZLabels
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ClosureZLabels

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel drp_drp native_tile_drp)

/-- `contLaunch` is in the DRP namespace (so it is covered by `drpLabel`). -/
theorem contLaunch_drp (p : Bool) : drpLabel (Tile.Construction.Labels.DRPString.contLaunch p) :=
    ⟨_, rfl⟩

theorem native_allDrp (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    AllDrp (GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) := by
  intro d a ha
  rcases native_tile_drp t d a ha with h | h
  · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Tile.Construction.Seed.RootedNative.nativeLabel_drp g
  · exact h

theorem fork_allDrp (t : PhysicalTile 3 String)
    (ht : ∀ d a, t d = some a → ∃ s, a = Tile.Construction.Labels.DRPString.drp s) : AllDrp t := by
  intro d a ha
  obtain ⟨s, rfl⟩ := ht d a ha
  exact drp_drp s

theorem station_allDrp (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.stationTiles p b) : AllDrp t := by
  simp only [Tile.Construction.Labels.DRPString.stationTiles, List.mem_append, List.mem_singleton]
      at ht
  rcases ht with (ht | ht) | rfl
  · simp only [Tile.Construction.Labels.DRPSourceNative.nativeTiles,
      Tile.Construction.Labels.DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_allDrp u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_allDrp u
  · apply fork_allDrp
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩

/-- A serial tile with DRP incoming/edge labels and a DRP final face is all-DRP. -/
theorem serial_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (i : Fin points.length) :
    AllDrp (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | exact hfinal

/-- A **non-final** serial tile is all-DRP whatever its final face (it never shows it). -/
theorem serial_nonlast_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n)) (i : Fin points.length)
    (hi : i.val + 1 < points.length) :
    AllDrp (Tile.Construction.Labels.DRPString.serialTile points producer incoming edge finalFace
        i) := by
  intro d a ha
  by_cases hz : i.val = 0
  all_goals
    simp only [Tile.Construction.Labels.DRPString.serialTile, hz, hi, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha with h1 h2 <;> cases ha
  all_goals first
    | exact hin
    | exact hedge _
    | (exfalso; omega)

theorem serial_list_allDrp (points : List Tile.Construction.Labels.DRPString.Pt)
    (producer : Tile.Construction.Labels.DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : drpLabel incoming) (hedge : ∀ n, drpLabel (edge n))
    (hfinal : drpLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.serialTiles points producer incoming edge
        finalFace) : AllDrp t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_allDrp points producer incoming edge finalFace hin hedge hfinal i

/-- Membership in `dropLast` of a `finRange` image: a non-final index. -/
theorem mem_dropLast_map_finRange {α : Type} {n : ℕ} (f : Fin n → α) (t : α)
    (ht : t ∈ ((List.finRange n).map f).dropLast) :
    ∃ i : Fin n, i.val + 1 < n ∧ f i = t := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
  simp only [List.length_dropLast, List.length_map, List.length_finRange] at hk
  refine ⟨⟨k, by omega⟩, by simp only; omega, ?_⟩
  simp [List.getElem_dropLast]

theorem headPoints_ne_nil : Tile.Construction.Labels.DRPString.headPoints ≠ [] := by
  rw [Tile.Construction.Labels.DRPString.headPoints, Tile.Construction.Labels.DRPString.polyline]
  exact List.cons_ne_nil _ _

theorem headTiles_ne_nil (p : Bool) (key launch : String) :
    Tile.Construction.Labels.DRPString.headTiles p key launch ≠ [] := by
  apply List.ne_nil_of_length_pos
  simp only [Tile.Construction.Labels.DRPString.headTiles,
      Tile.Construction.Labels.DRPString.serialTiles, List.length_map,
    List.length_finRange]
  exact List.length_pos_of_ne_nil headPoints_ne_nil

/-- **Route body.**  Every tile of `routeBodyTiles` is all-DRP: the only route tile that
shows the launch (`oldLaunch`/`contLaunch`) on `+z` is the head chain's last serial tile,
which `dropLast` removes. -/
theorem routeBody_allDrp (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Labels.DRPString.routeBodyTiles p cont n) : AllDrp t := by
  simp only [Tile.Construction.Labels.DRPString.routeBodyTiles,
      Tile.Construction.Labels.DRPString.routeTiles] at ht
  rw [List.dropLast_append_of_ne_nil (headTiles_ne_nil _ _ _)] at ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (((ht | rfl) | ht) | ht)
  · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
  · apply fork_allDrp
    intro d a ha
    unfold Tile.Construction.Labels.DRPString.tailFork at ha
    split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · exact serial_list_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) (drp_drp _) t ht
    · apply fork_allDrp
      intro d a ha
      unfold Tile.Construction.Labels.DRPString.middleFork at ha
      split_ifs at ha <;> cases ha <;> exact ⟨_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_dropLast_map_finRange _ t ht
    exact serial_nonlast_allDrp _ _ _ _ _ (drp_drp _) (fun _ => drp_drp _) i hi

/-- **Every kept DRP source role is all-DRP.**  Stations and route bodies by constructor;
the heads with `cont = true` show `contLaunch` (DRP namespace); the heads with
`cont = false` are the retired B0 heads `oldHead p`, excluded by `keepRaw`. -/
theorem raw_allDrp (i : Tile.Construction.Labels.DRPString.SourceRole)
    (hk : Tile.Construction.Labels.DRPString.keepRaw i) :
    AllDrp (Tile.Construction.Labels.DRPString.rawGen i) := by
  rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
  · exact station_allDrp _ _ _ (List.getElem_mem k.isLt)
  · exact routeBody_allDrp _ _ _ _ (List.getElem_mem k.isLt)
  · cases cont
    · exfalso
      have he : Tile.Construction.Labels.DRPString.rawGen (.inr (p, false)) =
          Tile.Construction.Labels.DRPString.oldHead p := rfl
      cases p
      · exact hk.1 he
      · exact hk.2 he
    · intro d a ha
      simp only [Tile.Construction.Labels.DRPString.rawGen,
          Tile.Construction.Labels.DRPString.routeHead, Tile.Construction.Labels.DRPString.headTile,
        ↓reduceIte] at ha
      split_ifs at ha
      · cases ha; exact drp_drp _
      · cases ha; exact contLaunch_drp p

/-- The repaired head: DRP on `−z`, the Q6SER port label on `+z`, blank elsewhere. -/
theorem repaired_face (d : Direction 3) (a : String)
    (ha : Tile.Construction.Labels.DRPString.repairedHead d = some a) :
    drpLabel a ∨ a = Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.repairedHead,
      Tile.Construction.Labels.DRPString.headTile] at ha
  split_ifs at ha
  · cases ha; exact Or.inl (drp_drp _)
  · cases ha; exact Or.inr rfl

end Tile.Construction.Seed.ClosureZLabels



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- **A family free of the presented namespace owns nothing of the source.** -/
theorem famOwned_of_free {Ns : String → Prop} {S : System 3 La}
    {f : PhysicalTile 3 La → PhysicalTile 3 String} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents Ns f σ Dom X) {k : Inv.Fam} (hF : Free Ns (InstInv.family k)) :
    FamOwned S f σ Dom X k := by
  intro u hu e he x hx hxe hs
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hs
  rw [hℓ] at hxe
  exact (hF x hx _ _ hxe (hP u hu e he ℓ hℓ)).elim

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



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

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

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

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- `Hrest` is the grammar list `Tile.Construction.Prefix.NorthStationHeads.HrestL`: the one
comparison of the literal list with its grammar. -/
theorem Hrest_toList : Hrest.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HrestL := by
  decide +kernel

theorem loH_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ loH.toList <+: c ∧ ¬ c <+: loH.toList := by
  decide +kernel

theorem loH_sep : Sep loH (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    loH_charSep

/-- The spelling of the launch port begins with `loH`. -/
theorem lo_headIn (n : Nat) : HeadIn [loH] (labelSpell (.north (.lo true .head n))) := by
  unfold loH
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

/-- The spelling of the reader port `ln o head 0` begins with `ln0H`. -/
theorem ln0_headIn : HeadIn [ln0H] (labelSpell (.north (.ln true .head ⟨0, by decide⟩))) := by
  unfold ln0H
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

/-- Two heads that are prefix-incomparable cannot both begin the same label. -/
theorem not_both {p : String} {H : List String} (hsep : Sep p H) {ℓ : String}
    (h1 : HeadIn [p] ℓ) (h2 : HeadIn H ℓ) : False := by
  obtain ⟨p', hp', hpre1⟩ := h1
  rcases List.mem_singleton.mp hp' with rfl
  obtain ⟨q, hq, hpre2⟩ := h2
  obtain ⟨hD1, hD2⟩ := hsep q hq
  rcases List.prefix_or_prefix_of_prefix hpre1 hpre2 with h' | h'
  · exact hD1 h'
  · exact hD2 h'

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

/-- **No face of any seam fork carries an odd-Q6SER-headed label** (four frames, two parities,
six faces, decided by the kernel from the generator: the output face is the RACE55
reset-terminal seam label, the others the PROBE terminal fork's labels). -/
theorem seamFork_off_oddL : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      ¬ Tile.Construction.Prefix.NorthStationHeads.HeadInL
          Tile.Construction.Prefix.NorthStationHeads.oddHeadsL l := by
  decide +kernel

theorem seamFork_off_odd : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList, ¬ HeadIn oddHeads l :=
  fun j p d l hl h =>
    seamFork_off_oddL j p d l hl (Tile.Construction.Prefix.NorthStationHeads.headInL_of_mem
        oddHeads_toList h)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Family.OwnedPresent
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

/-- A head list each of whose heads extends a head of `H'` has the smaller namespace. -/
theorem headIn_of_cover {H H' : List String}
    (hc : ∀ h ∈ H, (H'.any fun p => p.toList.isPrefixOf h.toList) = true) {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (hc p hp)
  exact ⟨q, hq, (List.isPrefixOf_iff_prefix.mp hqp).trans hpre⟩

theorem cover_odd_HOddL :
    ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
        (HOdd.any fun p => p.toList.isPrefixOf c) = true := by
  decide +kernel

theorem cover_odd_HOdd :
    ∀ h ∈ oddHeads, (HOdd.any fun p => p.toList.isPrefixOf h.toList) = true := fun h hh =>
  cover_odd_HOddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map oddHeads_toList
      hh)

theorem cover_rest_oddL :
    ∀ c ∈ loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
      (Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.any fun q => q.isPrefixOf c) =
          true := by
  decide +kernel

theorem cover_rest_odd :
    ∀ h ∈ loH :: ln0H :: Hrest,
      (oddHeads.any fun p => p.toList.isPrefixOf h.toList) = true := by
  intro h hh
  have hm : (loH :: ln0H :: Hrest).map String.toList =
      loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL := by
    rw [List.map_cons, List.map_cons, Hrest_toList]
  obtain ⟨q, hq, hpre⟩ :=
    List.any_eq_true.mp
        (cover_rest_oddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map hm hh))
  rw [← oddHeads_toList] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨p, hp, hpre⟩

/-- **`oddHeads` refines `HOdd`.** -/
theorem headIn_HOdd_of_oddHeads {ℓ : String} (h : HeadIn oddHeads ℓ) : HeadIn HOdd ℓ :=
  headIn_of_cover cover_odd_HOdd h

/-- **`loH`, `ln0H`, `Hrest` refine `oddHeads`.** -/
theorem headIn_odd_of_rest {ℓ : String} (h : HeadIn (loH :: ln0H :: Hrest) ℓ) :
    HeadIn oddHeads ℓ :=
  headIn_of_cover cover_rest_odd h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedPresent



end

-- source: Tile.Construction.Prefix.PrefixeTypedOwned
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

/-- **The repoint holds**: `Tile.Construction.Labels.PartialCatalog` installs
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` at `.q6e j`, which is `q6eTyped j` by
definition (`q6eTyped_eq_source`).  The structural family spells the same 101,568 frame-zero tiles
as the former literal family `Q6EvenString.family` (external Python census, an earlier draft
2026-10-14, script SHA-256 f4309a30…); the Lean development does not use that equality. -/
theorem repoint_holds (j : Fin 4) : Repoint j := rfl

variable {La : Type} [DecidableEq La]

end Tile.Construction.Prefix.PrefixeTypedOwned



end

-- source: Tile.Construction.Family.OwnedSpecial
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Model.ServiceInstallLayout (opp)

theorem seam_charSep : ∀ p ∈ seamStems, ∀ c ∈ ln0H.toList ::
    Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

theorem seam_sep_rest : ∀ p ∈ seamStems, Sep p (ln0H :: Hrest) := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    (seam_charSep p hp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem drp_stem_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ "c43-r1-DRP:".toList <+: c ∧ ¬ c <+: "c43-r1-DRP:".toList := by
  decide +kernel

theorem drp_stem_sep : Sep "c43-r1-DRP:" (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    drp_stem_charSep

theorem port_headIn : HeadIn [loH] Tile.Construction.Labels.DRPString.portLabel :=
    headIn_of_any (by decide)

/-- **`.drp j` is free of `HeadIn (ln0H :: Hrest)`**: its faces are in the namespace
`c43-r1-DRP:` or carry the launch literal. -/
theorem drp_free (j : Fin 4) : Free (HeadIn (ln0H :: Hrest)) (Inv.family (.drp j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1DRP.installed_sound j i d ℓ hℓ
  have hdrp : ∀ s' : String, Tile.Construction.Seed.RootedNative.drpLabel s' →
      ¬ HeadIn (ln0H :: Hrest) (Tile.Construction.Frames.Frozen.label j s') := by
    rintro s' ⟨out, rfl⟩
    have he : Tile.Construction.Frames.Frozen.label j ("c43-r1-DRP:" ++ out) =
        "c43-r1-DRP:" ++ (out ++ Tile.Construction.Frames.Frozen.suffix j) := String.append_assoc ..
    rw [he]
    exact not_headIn_of_sep drp_stem_sep
  rcases hs with ⟨r, hk, hr⟩ | hr
  · exact hdrp s (Tile.Construction.Seed.ClosureZLabels.raw_allDrp r hk _ s hr)
  · rcases Tile.Construction.Seed.ClosureZLabels.repaired_face _ s hr with h | rfl
    · exact hdrp s h
    · exact fun hin => not_both loH_sep (port_headIn.append _) hin

theorem lnE_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ lnE.toList <+: c ∧ ¬ c <+: lnE.toList := by
  decide +kernel

theorem loE_charSep : ∀ c ∈ ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
    ¬ loE.toList <+: c ∧ ¬ c <+: loE.toList := by
  decide +kernel

theorem lnE_sep : Sep lnE (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    lnE_charSep

theorem loE_sep : Sep loE (ln0H :: Hrest) :=
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      (Tile.Construction.Prefix.NorthStationHeads.map_cons_toList Hrest_toList ln0H)
    loE_charSep

theorem lnE_headIn : HeadIn [lnE] (labelSpell (.north (.ln false .head ⟨0, by decide⟩))) := by
  unfold lnE
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Tile.Construction.Prefix.State.sourceName]
       simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

theorem loE_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Tile.Construction.Prefix.State.sourceName]
       simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- The same base label in two frames: the frames agree. -/
theorem frame_eq_of_same {j j' : Fin 4} {a : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' a) :
        j = j' :=
  suffix_inj j j' ((String.append_right_inj a).mp h)

theorem cons_of_ln0 {ℓ : String} (h : HeadIn [ln0H] ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact List.mem_cons_self)

end Tile.Construction.Family.OwnedSpecial



end

-- source: Tile.Construction.Head.OwnershipOdd
section

set_option autoImplicit false

namespace Tile.Construction.Head.OwnershipOdd

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent

open Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_rest : HeadIn (ln0H :: Hrest) headLabel :=
  cons_of_ln0 ln0_headIn

theorem head_odd : HeadIn oddHeads headLabel :=
  headIn_odd_of_rest (headIn_mono head_rest
    (fun _ hp => List.mem_cons_of_mem _ hp))

theorem output_eq (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn (base true) (turnJ turn xp) =
      some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  rw [tile_face, base_output] <;> rfl

theorem presents_of_head (turn : Fin 4) (Ns : String → Prop)
    (hNs : Ns (Tile.Construction.Frames.Frozen.label turn headLabel)) :
    Presents Ns (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn) Dom Exempt := by
  intro u hu e he l hl
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hl
  have hlabel := Option.some.inj hl
  exact hlabel ▸ hNs

theorem presents_odd (turn : Fin 4) :
    Presents (HeadIn oddHeads) (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn) Dom
        Exempt :=
  presents_of_head turn _ (head_odd.append _)

theorem presents_rest (turn : Fin 4) :
    Presents (HeadIn (ln0H :: Hrest))
      (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn) Dom Exempt :=
  presents_of_head turn _ (head_rest.append _)

theorem presents_coarse (turn : Fin 4) :
    Presents (HeadIn HOdd) (Tile.Construction.Frames.Frozen.tile turn) (turnJ turn) Dom Exempt :=
  presents_of_head turn _ (headIn_HOdd_of_oddHeads (head_odd.append _))

theorem owned_of_rest_free (turn : Fin 4) (k : Inv.Fam)
    (h : Free (HeadIn (ln0H :: Hrest)) (Inv.family k)) :
    FamOwned Tile.Construction.Family.Owned.Sz (Tile.Construction.Frames.Frozen.tile turn)
        (turnJ turn) Dom Exempt k :=
  famOwned_of_free (presents_rest turn)
    (free_installed_of_old (HeadIn (ln0H :: Hrest)) k h
      (fun j p _ => not_headIn_of_stemIn seam_sep_rest (seam_grammar (j + 2) p)))

/-- The two Q6D keys cannot receive the HEAD output on its opposite face.
The odd LN key faces xp, while a receiver is being queried at xm. -/
theorem owned_q6d (turn j : Fin 4) :
    FamOwned Tile.Construction.Family.Owned.Sz (Tile.Construction.Frames.Frozen.tile turn)
        (turnJ turn)
      Dom Exempt (.q6d j) := by
  intro u hu e he x hx hxe _hs
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hxe
  exfalso
  have hrest : HeadIn (ln0H :: Hrest) (Tile.Construction.Frames.Frozen.label turn headLabel) :=
    head_rest.append _
  have hodd : HeadIn oddHeads (Tile.Construction.Frames.Frozen.label turn headLabel) :=
      head_odd.append _
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
      ⟨hx', _⟩ | ⟨j', p, _, rfl, _⟩
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx'
    obtain ⟨s0, ⟨p, hp⟩, hl⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i _ _ hxe
    rcases hp with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · cases p
      · have hbad : HeadIn [lnE] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
          rw [hl]
          exact lnE_headIn.append _
        exact not_both lnE_sep hbad hrest
      · have hj : turn = j := frame_eq_of_same hl
        subst j
        have hop : (turnJ turn xp).opposite = turnJ turn xm :=
          (turnJ_opp turn xp).symm
        rw [hop, Equiv.symm_apply_apply] at hd
        have hne : (xm : Direction 3) ≠ xp := by
          intro h
          cases h
        exact hne hd
    · cases p
      · have hbad : HeadIn [loE] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
          rw [hl]
          exact (loE_headIn 3).append _
        exact not_both loE_sep hbad hrest
      · have hbad : HeadIn [loH] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
          rw [hl]
          exact (lo_headIn 3).append _
        exact not_both loH_sep hbad hrest
  · exact seamFork_off_odd j' p _ _
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hodd

/-- Genuine whole-U5 ownership. Every one of the 21 installed family
constructors is covered by proved grammar or its explicit owner argument. -/
theorem head_owned (turn : Fin 4) :
    Tile.Construction.Family.ExemptWorld.OwnedX Tile.Construction.Family.Owned.Sz
        (Tile.Construction.Frames.Frozen.tile turn)
      (turnJ turn) Dom Exempt :=
  Tile.Construction.Family.OwnedFamAssembly.owned_odd_of_parts _ _ _ _ _ (presents_coarse turn)
    (fun j => owned_of_rest_free turn (.drp j) (drp_free j))
    (fun j => owned_of_rest_free turn (.f j) (Tile.Construction.Family.OwnedFamF.f_free j))
    (owned_q6d turn)
    (fun j => Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e (presents_odd turn) j
      (Tile.Construction.Prefix.PrefixeTypedOwned.repoint_holds j))
    (owned_z10b turn)

/-- Every actual P5-repaired receiver of an odd HEAD output has a source
in the same-frame complete Z10B base, with its xm face preserved. -/
theorem receiver_source_proof (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn xp).opposite = some (Tile.Construction.Frames.Frozen.label turn
        headLabel)) :
    ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      x = Tile.Construction.Frames.Frozen.tile turn y ∧ y xm = some headLabel := by
  have howned := head_owned turn (base true) rfl xp
    (fun h => h rfl) x hx (hf.trans (output_eq turn).symm)
    (by rw [output_eq]; rfl)
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp howned
  refine ⟨y, hy, he.symm, ?_⟩
  rw [← he, tile_face_opp] at hf
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hf
  have hl' : l = headLabel := Tile.Construction.Frames.Frozen.label_injective turn hlabel
  have hopposite : (xp : Direction 3).opposite = xm := rfl
  simpa only [hl', hopposite] using hl

end Tile.Construction.Head.OwnershipOdd



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.OwnershipOdd in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
open Tile.Construction.Orientation.Heads in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFrame in
open Tile.Construction.Family.OwnedFrameZero in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedSplit in
open Tile.Construction.Family.OwnedSpecial in
theorem solution :
    ∀ (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn xp).opposite = some (Tile.Construction.Frames.Frozen.label turn
        headLabel)),
    ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      x = Tile.Construction.Frames.Frozen.tile turn y ∧ y xm = some headLabel :=
  @Tile.Construction.Head.OwnershipOdd.receiver_source_proof
end
