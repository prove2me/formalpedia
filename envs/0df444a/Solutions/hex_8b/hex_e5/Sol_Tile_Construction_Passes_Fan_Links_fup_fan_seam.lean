-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.Links.fup_fan_seam
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:29:17.011954+00:00
-- url     : https://prove2.me/submissions/15b76317-b301-4458-ae50-d4b3cbef01be

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_e3.hex_0b.Thm_Tile_Construction_Passes_Fup_FanTables_fan_handoff_check
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Mathlib.Data.List.Chain
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.WF
import Lean.Elab.DocString.Builtin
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
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic.NormNum.Result
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.IntervalCases
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.BitVec.Basic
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

theorem sp_mem_shearGo : ∀ (rest : List Pt) (prev sp : Pt), sp ∈ shearGo prev sp rest
  | [], _, _ => by simp [shearGo]
  | cur :: rest, prev, sp => by
    unfold shearGo
    split_ifs <;> simp

end Tile.Geometry.Shear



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

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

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

end Tile.Checker.FiniteSingletonTrace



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

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

theorem template_head (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ((fanDriver p).template s b).head? = some ((fanDriver p).first s b) := by
  rfl

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_last)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH)

open Tile.Geometry.Shear (shP shear shearGo sp_mem_shearGo getLast?_append_some)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

/-- The last element of an append with a nonempty right part is the right part's last. -/
theorem getLast?_append_right {α : Type} (l₁ : List α) {l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? :=
  (getLast?_append_some (List.getLast?_eq_some_getLast h)).trans
    (List.getLast?_eq_some_getLast h).symm

/-- The shear after `prev` ends at the shifted last cell of `prev :: rest`. -/
theorem getLast?_shearGo : ∀ (rest : List Pt) (prev : Pt),
    (shearGo prev (shP prev) rest).getLast? = (prev :: rest).getLast?.map shP
  | [], _ => rfl
  | cur :: rest, prev => by
    have hne : shearGo cur (shP cur) rest ≠ [] :=
      List.ne_nil_of_mem (sp_mem_shearGo rest cur (shP cur))
    rw [List.getLast?_cons_cons, ← getLast?_shearGo rest cur]
    simp only [shearGo]
    split_ifs
    · exact getLast?_append_right
        (shP prev :: Tile.Geometry.Shear.bridge (shP prev) (shP cur) true) hne
    · exact getLast?_append_right
        (shP prev :: Tile.Geometry.Shear.bridge (shP prev) (shP cur) false) hne
    · exact getLast?_append_right [shP prev] hne

/-- **A sheared path ends at its shifted last cell.** -/
theorem getLast?_shear : ∀ L : List Pt, (shear L).getLast? = L.getLast?.map shP
  | [] => rfl
  | a :: rest => getLast?_shearGo rest a

/-- The cells of the head: its sheared polyline. -/
theorem HR_cells :
    HR.map cellR = shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline
        (headCorners (-1) 0)) := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eH_cells

/-- **The head ends at `(-1,18,7)`**: its last corner `(-1,18,0)`, shifted. -/
theorem HR_last : (HR.map cellR).getLast? = some (-1, 18, 7) := by
  rw [HR_cells, getLast?_shear,
    polyline_last _ (isChain_of_alignedB (headCorners (-1) 0) (by decide))]
  decide

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Geometry.Shear (nsP)

open Tile.Geometry.Shear (crossDown crossUp Step)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch parityBit)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

end Tile.Construction.Passes.Fup.G4Rows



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

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

end Tile.Construction.Passes.Fup.PieceGenerated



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

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

theorem getLast?_cell_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).getLast?.map Entry.cell = l.getLast?.map Entry.cell := by
  rw [shiftEntries_eq_map, List.getLast?_map, Option.map_map]
  rfl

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

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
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

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

theorem headTable_zero_ne_nil (p : Bool) : headTable 0 p ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> decide +kernel

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  unfold headRow
  rw [headTable_shift j p]
  exact headD_row_shift _ _ (headTable_zero_ne_nil p)

/-- `l.dropLast ++ [l.getLastD d] = l` for a nonempty list, whatever the default. -/
theorem dropLast_append_getLastD {α : Type} :
    ∀ (l : List α) (d : α), l ≠ [] → l.dropLast ++ [l.getLastD d] = l
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: l, d, _ => by
    have ih := dropLast_append_getLastD (b :: l) d (List.cons_ne_nil _ _)
    show a :: ((b :: l).dropLast ++ [(b :: l).getLastD d]) = a :: b :: l
    rw [ih]

/-- A list's head is its head cell with its own row. -/
theorem head?_of_cell {l : List Entry} {c : ℤ × ℤ × ℤ} (h : l.head?.map Entry.cell = some c) :
    l.head? = some (c.1, c.2.1, c.2.2, (l.headD (0, 0, 0, 0)).row) := by
  cases l with
  | nil => cases h
  | cons e l =>
    have h' : e.cell = c := Option.some.inj h
    subst h'
    rfl

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

/-- The last pass-0 cell is the piece's last cell. -/
theorem getLast?_cell_of_cells {T : List Entry} {L : List Tile.Construction.Passes.Lift.Lift1J.Pt}
    (hT : T.map Entry.cell = L) : T.getLast?.map Entry.cell = L.getLast? := by
  rw [← hT, List.getLast?_map]

theorem headTable_head_cell_one : ∀ p : Bool,
    (headTable 0 p).head?.map Entry.cell = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

theorem headTable_head_one (p : Bool) :
    (headTable 0 p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) :=
  head?_of_cell (headTable_head_cell_one p)

theorem headTable_head : ∀ (j : Fin 9) (p : Bool),
    (headTable j p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) := by
  intro j p
  rw [headTable_shift j p, head?_shiftEntries, headTable_head_one p, headRow_shift j p]
  rfl

theorem headTable_ne_nil (j : Fin 9) (p : Bool) : headTable j p ≠ [] := by
  intro h
  have hh := headTable_head j p
  rw [h] at hh
  cases hh

theorem headLast_cell_one : ∀ p : Bool,
    ((headTable 0 p).getLast?.map Entry.cell) = some ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  intro p
  rw [getLast?_cell_of_cells (headTable_cells0 p)]
  exact Tile.Construction.Passes.Fup.Cells.HR_last

theorem headLast_cell : ∀ (j : Fin 9) (p : Bool),
    (headLast j p).cell = ((-1 : ℤ), (18 : ℤ), (7 : ℤ)) := by
  intro j p
  have h := headLast_cell_one p
  rw [← getLast?_cell_shiftEntries (876 * j.val), ← headTable_shift j p,
    List.getLast?_eq_some_getLast (headTable_ne_nil j p)] at h
  unfold headLast
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (headTable_ne_nil j p)]
  exact Option.some.inj h

theorem headBody_append : ∀ (j : Fin 9) (p : Bool),
    headBody j p ++ [headLast j p] = headTable j p := by
  intro j p
  exact dropLast_append_getLastD _ _ (headTable_ne_nil j p)

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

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

/-- **One checked route step is a face match**, at every offset. -/
theorem check_link {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hstep, -⟩, hrecv⟩, -⟩, -⟩ := h
  have hmem : inventoryTileAt b.row ∈
      Tile.Construction.Passes.Fup.PieceGenerated.receivers (inventoryTileAt a.row)
        (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell) := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.receivers_indices, hrecv]
    simp
  unfold Tile.Construction.Passes.Fup.PieceGenerated.receivers at hmem
  cases ha : inventoryTileAt a.row (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
      b.cell) with
  | none => rw [ha] at hmem; simp at hmem
  | some l =>
    rw [ha] at hmem
    dsimp only at hmem
    rw [← Tile.Construction.Passes.Fup.PieceGenerated.portIndex_lookup,
      Tile.Checker.FiniteSingletonTrace.PortIndex.mem_lookup_iff _
        Tile.Construction.Passes.Fup.PieceGenerated.tileSet
            Tile.Construction.Passes.Fup.PieceGenerated.portIndex_check] at hmem
    refine ⟨(Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite, ?_, l,
        hmem.2, ?_⟩
    · have hb : cellPos b.cell =
          nbr (cellPos a.cell) (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
              b.cell) := by
        rw [Tile.Construction.Passes.Fup.PieceGenerated.cellPos_nbr, hstep]
      show Position.translate _ (Position.translate v (cellPos b.cell)) =
        Position.translate v (cellPos a.cell)
      rw [hb]
      simp only [nbr, Position.translate, Direction.step_opposite]
      abel
    · show inventoryTileAt a.row
          (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite.opposite =
              some l
      rw [Direction.opposite_opposite]; exact ha

theorem check_tail {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) :
    rawRouteCheck (a.cell :: occ) (b :: rest) = true := by
  simp only [rawRouteCheck, Bool.and_eq_true] at h
  exact h.2

/-- Every suffix of a checked route is checked (with a longer blocker list). -/
theorem check_suffix : ∀ {occ : List Cell} (l : List Entry) {m : List Entry},
    m ≠ [] → rawRouteCheck occ (l ++ m) = true → ∃ occ', rawRouteCheck occ' m = true
  | occ, [], _, _, h => ⟨occ, h⟩
  | occ, a :: l, m, hm, h => by
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, l ++ m = b :: rest := by
      cases hl : l ++ m with
      | nil => exact absurd (List.append_eq_nil_iff.mp hl).2 hm
      | cons b rest => exact ⟨b, rest, rfl⟩
    have h' : rawRouteCheck occ (a :: b :: rest) = true := by
      rw [← hbr]; simpa using h
    have ht := check_tail h'
    rw [← hbr] at ht
    exact check_suffix l hm ht

/-- The last step of a checked route is a face match. -/
theorem check_last_link {occ : List Cell} (l : List Entry) {a b : Entry}
    (h : rawRouteCheck occ (l ++ [a, b]) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  obtain ⟨occ', h'⟩ := check_suffix l (by simp) h
  exact check_link h' v

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

theorem placed_fupMoves (side : Fin 4) (f : NativeFrame) (v : Position 3) (es : List Entry) :
    (fupMoves side v es).map (fun m => (f.place m.1, m.2)) =
        (es.map (rawAt v)).map (phi side f) := by
  simp only [fupMoves, List.map_map]
  rfl

section Root

variable (root : Root)

theorem fupFrame_turn (pass : Fin 9) :
    (root.fupFrame pass).turn = Tile.Construction.Passes.Fup.String.outerFrame root.side := by
  rw [← cbpFrameIndex_eq_outerFrame, ← root.frame_eq]
  rfl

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

theorem head_placed (pass : Fin 9) :
    placed (.fupHead root pass) =
      ((Tile.Construction.Passes.Fup.RouteTables.headTable pass (root.fupParity pass)).map
          (rawAt 0)).map
        (phi root.side (root.fupFrame pass)) :=
  placed_fupMoves _ _ _ _

theorem ofsAt_shift : ∀ (l : ℕ) (u : Position 3),
    Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate Tile.Construction.Passes.Fup.Seam.V
        u) l =
      Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt u l)
  | 0, _ => rfl
  | l + 1, u => ofsAt_shift l (Position.translate Tile.Construction.Passes.Fup.Seam.V u)

theorem parAt_succ : ∀ (q : Bool) (k : ℕ),
    Tile.Construction.Passes.Fup.Stage.parAt q (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt q k
  | _, 0 => rfl
  | q, k + 1 => parAt_succ (!q) k

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

theorem getLast?_head (pass : Fin 9) :
    (placed (.fupHead root pass)).getLast? =
      some (phi root.side (root.fupFrame pass)
        (rawAt 0 (Tile.Construction.Passes.Fup.RouteTables.headLast pass
            (root.fupParity pass)))) := by
  rw [head_placed, ← Tile.Construction.Passes.Fup.RouteTables.headBody_append]
  simp

end Root

end Tile.Construction.Passes.Fup.Links

open Tile.Construction.Passes.Fup.Links in
#print axioms check_link



end

-- source: Tile.Construction.Intake.MigratedCore
section

set_option autoImplicit false

namespace Tile.Construction.Intake.MigratedCore

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Family)

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)

noncomputable section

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

end

end Tile.Construction.Intake.MigratedCore



end

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink check_last_link stationOrigin_pos shift_place ofsAt_shift)

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink check_last_link stationOrigin_pos shift_place ofsAt_shift)

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem spell_header (q : Bool) :
    spell (.north (.lo q .header 3)) = headerText q := by
  cases q <;> decide +kernel

/-- `FAN0` occurs twice (outer namespace and `kFAN0.14`); a replacement certificate records
both occurrences and the three rejected intervals. -/
theorem fan0_replace (q : Bool) (side : Fin 4) :
    (headerText q).replace "FAN0" ("FAN" ++ toString side.val) = sideHeader side q := by
  let s := headerText q
  let a : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let b : s.toSlice.Pos := s.toSlice.pos ⟨11⟩ (by cases q <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨39⟩ (by cases q <;> decide)
  let d : s.toSlice.Pos := s.toSlice.pos ⟨43⟩ (by cases q <;> decide)
  have hpre : NoMatchRange s "FAN0" 0 a.offset.byteIdx := by
    cases q <;> decide +kernel
  have hmid : NoMatchRange s "FAN0" b.offset.byteIdx c.offset.byteIdx := by
    cases q <;> decide +kernel
  have hsuf : NoMatchRange s "FAN0" d.offset.byteIdx s.utf8ByteSize := by
    cases q <;> decide +kernel
  have hm1 : s.toByteArray.extract a.offset.byteIdx b.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have hm2 : s.toByteArray.extract c.offset.byteIdx d.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have valid : IsValidSearchFrom "FAN0" s.toSlice.startPos
      [.rejected s.toSlice.startPos a, .matched a b,
       .rejected b c, .matched c d,
       .rejected d s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched (by cases q <;> decide)
    · intro x _ hx
      exact noMatchRange_sound s "FAN0" (by decide)
        0 a.offset.byteIdx hpre x (Nat.zero_le _)
        (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx)
    · apply IsValidSearchFrom.matched
      · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
          (by decide)).mpr (by simpa using hm1)
      · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
        · intro x hx hy
          exact noMatchRange_sound s "FAN0" (by decide)
            b.offset.byteIdx c.offset.byteIdx hmid x
            (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
            (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
        · apply IsValidSearchFrom.matched
          · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
              (by decide)).mpr (by simpa using hm2)
          · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
            · intro x hx hy
              exact noMatchRange_sound s "FAN0" (by decide)
                d.offset.byteIdx s.utf8ByteSize hsuf x
                (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
                (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
            · exact .endPos
  change s.replace "FAN0" ("FAN" ++ toString side.val) = _
  rw [replace_of_certificate s "FAN0" ("FAN" ++ toString side.val) (by decide) _ valid]
  fin_cases side <;> cases q <;> decide +kernel

theorem no_bf0 (side : Fin 4) (q : Bool) (r : String) :
    (sideHeader side q).replace "BF0" r = sideHeader side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The FAN header port of every side is the FUP handoff label.** -/
theorem fan_header_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.north (.lo q .header 3)) =
      if q then Tile.Construction.Passes.Fup.String.fanOdd side else
                  Tile.Construction.Passes.Fup.String.fanEven side := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell, spell_header, fan0_replace, no_bf0]
  fin_cases side <;> cases q <;> decide +kernel

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink check_last_link stationOrigin_pos shift_place ofsAt_shift)

section Root

variable (root : Root)

theorem fanStation_placed (c : Fin root.fanWord.bits.length) :
    placed (.fanStation root c) =
      ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)).map (translateMove (pos (32 * (c.val : ℤ)) 0 0))).map
        (phiF root.side root.fanFrame) := by
  rw [← stationOrigin_pos (D := Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) rfl
      c.isLt]
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_map]
  rfl

theorem fanStation_head (c : Fin root.fanWord.bits.length) :
    (placed (.fanStation root c)).head? =
      some (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
            (root.fanStateAt c.val)
          false .lu))) := by
  rw [fanStation_placed, List.head?_map, List.head?_map]
  have h : (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt)).head? =
      some (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (root.fanStateAt c.val)
        false .lu) :=
    Tile.Construction.Passes.Fan.Driver.template_head _ _ _
  rw [h]
  rfl

attribute [local irreducible] FCh

theorem fanFrame_place (u : Position 3) :
    root.fanFrame.place u =
      (root.fupFrame 8).place (Position.translate Tile.Construction.Passes.Fup.Seam.V u) := by
  unfold Root.fanFrame Root.fupFrame
  rw [shift_place, shift_place]
  show root.fupFirstFrame.place (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
      Tile.Construction.Passes.Fup.Seam.V 0) 8 + u) = _
  rw [ofsAt_shift]
  simp only [Position.translate]
  congr 1
  change Tile.Construction.Passes.Fup.Seam.V+Tile.Construction.Passes.Fup.Stage.ofsAt 0 8+u=
    Tile.Construction.Passes.Fup.Stage.ofsAt 0 8+(Tile.Construction.Passes.Fup.Seam.V+u)
  abel

theorem fanParity_eq : root.fanParity = !root.fupParity 8 := by
  unfold Root.fanParity Root.fupParity
  exact Tile.Construction.Passes.Fup.Links.parAt_succ _ 8

theorem launch_zm (q : Bool) :
    Tile.Construction.Intake.MigratedCore.fupLaunchTile q zm =
      some (if q then ⟨7884, by decide⟩ else ⟨7885, by decide⟩) := by
  rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]
  cases q <;> decide

theorem launch_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fup.String.labelName side
        (if q then ⟨7884, by decide⟩ else ⟨7885, by decide⟩) =
      Tile.Construction.Passes.Fan.String.labelName side (.north (.lo (!q) .header 3)) := by
  rw [HeaderLabel.fan_header_label]
  cases q <;> simp [Tile.Construction.Passes.Fup.String.labelName]

/-- **FUP-to-FAN seam** (`PieceJoin.fupFan`): the last head tile of pass `8` links to the
first tile of FAN station column `0`. -/
theorem fup_fan_seam_proof (pass : Fin 9) (last : pass.val = 8) (c : Fin root.fanWord.bits.length)
    (first : c.val = 0) :
    Seam (placed (.fupHead root pass)) (placed (.fanStation root c)) := by
  have hpass : pass = 8 := Fin.ext last
  subst hpass
  rcases c with ⟨c, hc⟩
  simp only at first
  subst first
  intro a b ha hb
  rw [Tile.Construction.Passes.Fup.Links.getLast?_head] at ha
  rw [fanStation_head] at hb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  have hcheck := Tile.Construction.Passes.Fup.FanTables.fan_handoff_check (root.fupParity 8)
  rw [← Tile.Construction.Passes.Fup.RouteTables.headBody_append, List.append_assoc] at hcheck
  obtain ⟨e, hpos, l, hb, ha⟩ :=
    check_last_link (Tile.Construction.Passes.Fup.RouteTables.headBody 8 (root.fupParity 8)) hcheck
        0
  have hlast := Tile.Construction.Passes.Fup.RouteTables.headLast_cell 8 (root.fupParity 8)
  have hbpos : (rawAt 0 (Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8))).1=pos
      (-1) 18 8 := by
    simp [rawAt,Tile.Construction.Passes.Fup.FanTables.fanLU,
        Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
          Tile.Construction.Passes.Fup.PieceGenerated.pos,Position.translate,pos]
  have hapos : (rawAt 0 (Tile.Construction.Passes.Fup.RouteTables.headLast 8
      (root.fupParity 8))).1=pos (-1) 18 7 := by
    change Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).cell)=_
    rw [hlast]
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,Position.translate,pos]
  have hp := hpos
  rw [hbpos,hapos] at hp
  have he : e = zm := by
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;> first | rfl | exact absurd hp (by decide)
  subst he
  have hb' : Tile.Construction.Intake.MigratedCore.fupLaunchTile (root.fupParity 8) zm = some l :=
      hb
  have hl : l = if root.fupParity 8 then ⟨7884, by decide⟩ else ⟨7885, by decide⟩ :=
    Option.some.inj (hb'.symm.trans (launch_zm _))
  have hlabel : Tile.Construction.Passes.Fup.String.labelName root.side l =
      Tile.Construction.Passes.Fan.String.labelName root.side
          (.north (.lo root.fanParity .header 3)) := by
    rw [hl, fanParity_eq]
    exact launch_label root.side (root.fupParity 8)
  have ha' := ha
  dsimp only [rawAt] at ha' 
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink (root.fupFrame 8)
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).cell))
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8)).cell))
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName root.side)
      (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).row))
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName root.side)
      (Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity .header false .lu))
          zm hpos
    (Tile.Construction.Passes.Fup.String.labelName root.side l)
    (by
      rw [hlabel]
      simp [GlueLift.liftTile_apply, Tile.Construction.Passes.Fan.StructuralReader.readerTile])
    (by simp [GlueLift.liftTile_apply, ha'])
  have hturn := Tile.Construction.Passes.Fup.Links.fupFrame_turn root 8
  convert hlink using 1
  · unfold phi Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
    rw [hturn]
    rfl
  · unfold phiF
    apply Prod.ext
    · show root.fanFrame.place _ = (root.fupFrame 8).place _
      rw [fanFrame_place]
      apply congrArg (fun q : Position 3 => (root.fupFrame 8).place q)
      funext a
      fin_cases a <;> simp [translateMove, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
        Tile.Construction.Passes.Fup.PieceGenerated.cellPos, Position.translate_apply,
        Tile.Construction.Passes.Fup.Seam.V, Tile.Construction.Passes.Fup.FanTables.fanLU,
            Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell]
    · show fanTile root.side _ = Tile.Construction.Frames.Frozen.tile (root.fupFrame 8).turn _
      rw [hturn]
      rfl

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms HeaderLabel.fan_header_label



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.Links in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
open Tile.Construction.Passes.Fan.Spelling in
open Tile.Construction.Labels.StringReplaceCertificate in
open _root_.String in
open String.Slice in
open String.Slice.Pattern in
open String.Slice.Pattern.Model in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
theorem solution :
    ∀ (root : Root) (pass : Fin 9) (last : pass.val = 8) (c : Fin root.fanWord.bits.length)
    (first : c.val = 0),
    Seam (placed (.fupHead root pass)) (placed (.fanStation root c)) :=
  @Tile.Construction.Passes.Fan.Links.fup_fan_seam_proof
end
