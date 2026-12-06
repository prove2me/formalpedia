-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:58:32.870832+00:00
-- url     : https://prove2.me/submissions/73886633-2b5d-4941-9d96-46bd5bf49daa

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Theorems.hex_1b.hex_c6.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_baseWord_good
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Std.Data.String.ToNat
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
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
import Init.Tactics
import Lean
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
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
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
import Lean.Elab.Tactic.Omega
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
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

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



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

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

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

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx lastOf)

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

theorem NoHot.append {a b : String} (ha : NoHot a) (hb : NoHot b) :
    NoHot (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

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

theorem Cold.app {a b : String} (ha : Cold a) (hb : Cold b) : Cold (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoHot.append ha.2 hb.2⟩

theorem cold_par (p : Parity) : Cold (paritySpell p) := by
  cases p <;> exact ⟨by decide, by simp [NoHot, paritySpell]⟩

theorem cold_nat (n : Nat) : Cold (toString n) :=
  ⟨noByte_toString 76 (by decide) n, noHot_nat n⟩

theorem cold_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Cold a) (hb : Cold b) : Cold (if c then a else b) := by
  split <;> assumption

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]
  omega

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

theorem good_cons_key {w : List Piece} (hw : GoodW w) : GoodW (.key :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · trivial
  · exact hw x hx

theorem good_cons_txt {s : String} {w : List Piece}
    (hs : 0 < s.utf8ByteSize) (hc : Cold s) (hw : GoodW w) : GoodW (.txt s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hs, hc.1, hc.2⟩
  · exact hw x hx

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

theorem baseR_word (p : Parity) (l : LR) (hne : l ≠ .launch) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l =
        renderW oldState oldKey (routeBaseWord p l) := by
  cases l <;> (try exact (hne rfl).elim) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR, routeBaseWord, keyedWord,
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
      Tile.Construction.Passes.Lift.Lft1Route.routeKeyName, oldKey, renderW, pieceStr, List.map] <;>
    simp only [concat_cons, concat_nil, String.append_empty, String.empty_append,
      String.append_assoc]

theorem routeBaseWord_good (p : Parity) (l : LR) : GoodW (routeBaseWord p l) := by
  cases l <;>
    simp only [routeBaseWord, keyedWord, Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;> ((
                                                                        repeat (first
                                                                            | exact good_nil
                                                                            | refine good_cons_state ?_
                                                                            | refine good_cons_key ?_
                                                                            | (refine good_cons_txt ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                          first
                                                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                                                              | (refine ⟨?_, ?_⟩
                                                                                                 · decide
                                                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot]))))); skip]))))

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

theorem trv_parity (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.paritySpell p = paritySpell p := by
  cases p <;> rfl

theorem trv_source_mode (mu : Mode) :
    Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) =
      (if mu then "TRV.HT" else "TRV.HD") := by
  cases mu
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_D
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_T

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

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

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

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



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

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

attribute [local irreducible] Avoid

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

theorem lit {s : String} (hM : Avoid 'M' s) (hY : Avoid 'Y' s) : Avoid c s := by
  rcases hc with rfl | rfl <;> assumption

theorem par (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid c (paritySpell p) := by
  apply lit c hc <;> cases p <;> simp [Avoid, paritySpell]

theorem bit (b : Bool) : Avoid c (bitSpell b) := by
  apply lit c hc <;> cases b <;> simp [Avoid, bitSpell]

theorem edge (e : StoreEdge) : Avoid c (storeEdgeSpell e) := by
  apply lit c hc <;> cases e <;> simp [Avoid, storeEdgeSpell]

theorem key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  apply lit c hc <;> cases k <;> simp
                                  [Avoid, Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]

theorem digits (n : Nat) : Avoid c (toString n) :=
  avoid_nat c (by rcases hc with rfl | rfl <;> decide) n

theorem state (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q n =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; ((
                                                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                      first
                                                                                          | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                          | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                          | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                              simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))
  | header =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; ((
                                                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                      first
                                                                                          | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                          | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                          | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                              simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))
  | final k =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]; ((
                                                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                      first
                                                                                          | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                          | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                          | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                              simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))

theorem scopedName (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (sourceStateName p s) := by
  dsimp only [sourceStateName]
  exact avoid_append (avoid_append (par c hc p) (lit c hc (by simp [Avoid]) (by simp [Avoid])))
    (state c hc s)

theorem routeKey (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by
  apply lit c hc <;> cases k <;> simp [Avoid, Tile.Construction.Passes.Lift.Lft1Route.routeKeyName]

theorem resetToken (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none => exact avoid_append (lit c hc (by simp [Avoid]) (by simp [Avoid])) (state c hc s)
  | some k =>
    cases k with
    | D => exact key c hc .D
    | T => exact key c hc .T
    | dormantBad => exact key c hc .dormantBad

theorem copyName (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.passName j) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.passName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
          first
              | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
              | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
              | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                  simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))

theorem copyKey (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.passKey]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
          first
              | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
              | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
              | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                  simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))

theorem copyMode (mu : Bool) : Avoid c (Tile.Construction.Passes.Lift.CopyFamily.modeName
    mu) := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
          first
              | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
              | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
              | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                  simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))

theorem tuple (tr : Transition) : Avoid c (transitionTuple tr) := by
  dsimp only [transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                        | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                            simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))

theorem northBase (s : String) (hs : Avoid c s) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Spelling.northBase s) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northBase]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                     | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                     first
                                                         | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                         | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                         | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                             simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))

theorem north (g : NorthPort) : Avoid c (northPortSpell g) := by
  cases g
  case bridge tr n out => dsimp only [northPortSpell]; ((
                                                           repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                               first
                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                         first
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
  all_goals
    dsimp only [northPortSpell]
    apply northBase c hc
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                    | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                        simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem guide (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : GuidePort) : Avoid c (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> ((
                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                      first
                                                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                first
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                    | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                          first
                                                                              | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                              | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                              | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                  simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem reset (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    Avoid c (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                  | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                      simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem shear (s : String) (k : Nat) (hs : Avoid c s) :
    Avoid c (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                     | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                           first
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                     first
                                                         | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                         | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                         | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                             simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))

theorem base (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (l : LL) : Avoid c (Tile.Construction.Passes.Lift.Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL]
  all_goals first
    | exact north c hc _
    | exact guide c hc _ _ _
    | exact reset c hc _ _
    | ((
          repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
              first
                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                  | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                        first
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                            | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                  first
                                      | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                      | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                      | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                          simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem station (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (l : LL) : Avoid c (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) := by
  induction l
  case shear l k ih => exact shear c hc _ k ih
  case missing => change Avoid c "<missing-crossing>"; ((
                                                           repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                               first
                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                         first
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
        Tile.Construction.Passes.Lift.Lift1J.spellW]
    exact base c hc p s b _

theorem routeBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (l : LR) :
        Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l
  case launch =>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    cases k <;> ((
                    repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                        first
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                            | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                  first
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                      | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                            first
                                                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                    simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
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
          Tile.Construction.Passes.Lift.Lft1Route.keyed]
    try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                    | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                        simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem route (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (l : LR) :
        Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; ((
                                                           repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                               first
                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                         first
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    exact routeBase c hc p k _

theorem copyBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu b : Bool) (l : LL) :
    Avoid c (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.baseL p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b l)) := by
  rw [baseL_word, copySpell_word _ _ _ (baseWord_good p b l)]
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [baseWord, stateWord, transitionWord, renderW, pieceStr, List.map,
      concat_cons, concat_nil] <;> repeat' ((
                                               first
                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                         first
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                   first
                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))

theorem copyStation (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu b : Bool) (l : LL) : Avoid c
    (Tile.Construction.Passes.Lift.Lift1J.spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell
        j mu ∘
      Tile.Construction.Passes.Lift.Lift1J.baseL p
          Tile.Construction.Passes.Lift.CopyFamily.identityState b) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; ((
                                                           repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                               first
                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                         first
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellW, Function.comp_apply]
    exact copyBase c hc p j mu b _

theorem trvHeader (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Bool) : Avoid c
    (Tile.Construction.Travel.TrvRoute.trvLaunch p (if mu then .T else .D)) := by
  dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
      Tile.Construction.Travel.TrvSpelling.northPortSpell,
    Tile.Construction.Travel.TrvSpelling.northBase,
        Tile.Construction.Travel.TrvSpelling.sourceStateName]
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.trv_source_mode]
  simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.trv_parity]
  repeat' ((
              first
                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                  | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                        first
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                            | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                  first
                                      | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                      | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                      | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                          simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))

theorem copyLaunch (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) : Avoid c (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
    repeat' ((
                first
                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                    | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                          first
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                    first
                                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                        | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                            simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))
  · exact trvHeader c hc p.flip mu

theorem copyRouteBase (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) (l : LR) : Avoid c (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu
        l) := by
  by_cases h : l = .launch
  · subst l
    exact copyLaunch c hc p j mu
  · rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne p j mu l h, baseR_word p l h,
      copySpell_word _ _ _ (routeBaseWord_good p l)]
    cases l <;> (try exact (h rfl).elim) <;>
      dsimp only [routeBaseWord, keyedWord, renderW, pieceStr, List.map,
        concat_cons, concat_nil]
    all_goals
      try simp only [Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
      ((
          repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
              first
                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                  | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                        first
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                            | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                            | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                  first
                                      | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                      | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                      | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                      | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                          simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))

theorem copyRoute (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Bool) (l : LR) : Avoid c (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) := by
  induction l
  case shear l n ih => exact shear c hc _ n ih
  case missing => change Avoid c "<missing-crossing>"; ((
                                                           repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                               first
                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.tuple c hc _
                                                                   | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                         first
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.state c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.scopedName c hc _ _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.resetToken c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.routeKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyName c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyKey c hc _
                                                                             | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.copyMode c hc _
                                                                             | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.Construction.Passes.Tdm.CrossOrient.LftClean Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.digits c hc _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.par c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.bit c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.edge c hc _
                                                                                       | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.key c hc _
                                                                                       | (apply Tile.Construction.Passes.Tdm.CrossOrient.LftClean.lit c hc <;>
                                                                                           simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid])))))))))
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    exact copyRouteBase c hc p j mu _

/-- Both original LIFT1 and COPY, with their actual source-supported faces. -/
theorem receiving_proof {L : String} {d : Direction 3} (h :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft L d) :
    Avoid c L := by
  rcases h with h | h
  · rcases h with ⟨gamma,⟨p,s,b,en,hen,e,he⟩,rfl,hd⟩ | ⟨p,k,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
      exact station c hc p s b l
    · exact route c hc p k l
  · rcases h with ⟨p,j,mu,b,gamma,⟨en,hen,e,he⟩,rfl,hd⟩ | ⟨p,j,mu,l,hl,rfl,hd⟩
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag]
      exact copyStation c hc p j mu b l
    · exact copyRoute c hc p j mu l

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.CrossOrient in
open Tile.Construction.Passes.Tdm.CrossOrient.LftClean in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab) in
open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy) in
open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm) in
open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord in
theorem solution :
    ∀ (c : Char) (hc : c = 'M' ∨ c = 'Y') {L : String} {d : Direction 3} (h :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft L d),
    Avoid c L :=
  @Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving_proof
end
