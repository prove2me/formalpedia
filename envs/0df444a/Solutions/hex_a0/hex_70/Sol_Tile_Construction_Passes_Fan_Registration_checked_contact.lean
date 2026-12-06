-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.Registration.checked_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:11:15.916326+00:00
-- url     : https://prove2.me/submissions/17c0b846-f54d-46f0-b27d-3a5e65cc8917

import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Theorems.hex_13.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_spell_injective
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Theorems.hex_39.hex_e2.Thm_Tile_Construction_Family_FNs_fanNs_owner
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib.Data.List.Basic
import Mathlib.Tactic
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
import Std.Data.String.ToNat
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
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

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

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

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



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

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Passes.Fan.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.String

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem own_stock_union_launchers :
    canonicalFanFamily.stock = ownFamily.stock ∪ bfLauncherFamily.stock := by
  simp only [canonicalFanFamily, ownFamily, Tile.Construction.Family.Family.stock_union]

theorem stock_sourceFamily (side : Fin 4) :
    (sourceFamily side).stock =
      ownFamily.stock.image (Tile.ATAM.GlueLift.liftTile (labelName side)) :=
  Tile.Construction.Family.Family.stock_lift _ _

theorem mem_sourceFamily_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sourceFamily side).stock ↔
      ∃ s ∈ ownFamily.stock,
        Tile.ATAM.GlueLift.liftTile (labelName side) s = t := by
  rw [stock_sourceFamily]
  exact Finset.mem_image

theorem stock_family (side : Fin 4) :
    (family side).stock =
      (sourceFamily side).stock.image (Tile.Construction.Frames.Frozen.tile (outerFrame side)) :=
  Tile.Construction.Frames.Frozen.stock_family _ _

theorem mem_family_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family side).stock ↔
      ∃ s ∈ (sourceFamily side).stock,
        Tile.Construction.Frames.Frozen.tile (outerFrame side) s = t := by
  rw [stock_family]
  exact Finset.mem_image

end Tile.Construction.Passes.Fan.String



end

-- source: Tile.Construction.Passes.Fan.Orientation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Orientation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward guidePoints sourcePoint)

open Tile.Construction.Passes.Fan.StructuralStore (tile2)

theorem opp_ne (d : Direction 3) : d.opposite ≠ d := by
  revert d; decide

/-- The receiving face of an oriented tile is unique. -/
theorem oriented_unique {t : PhysicalTile 3 Label} {d0 d : Direction 3} (h : Oriented t d0)
    {g : Label} (hd : t d = some g) (hr : recv g = d) : d = d0 := by
  by_contra hne
  have := h.2 d g hne hd
  rw [hr] at this
  exact opp_ne d this.symm

theorem tile2_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite) : Oriented (tile2 d₁ g₁ d₂ g₂) d₁ := by
  refine ⟨⟨g₁, by simp [tile2], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile2 at h
  rw [if_neg hd] at h
  split_ifs at h with h2
  · cases h; exact h2.trans h₂

theorem tile3_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite)
    (h₃ : d₃ = (recv g₃).opposite) : Oriented (tile3 d₁ g₁ d₂ g₂ d₃ g₃) d₁ := by
  refine ⟨⟨g₁, by simp [tile3], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile3 at h
  rw [if_neg hd] at h
  split_ifs at h with h2 h3
  · cases h; exact h2.trans h₂
  · cases h; exact h3.trans h₃

/-- A patch that keeps the receiving face receiving and only adds sending faces. -/
theorem patch_oriented {t t' : PhysicalTile 3 Label} {d0 : Direction 3} (ht : Oriented t d0)
    (h0 : ∃ g, t' d0 = some g ∧ recv g = d0)
    (h : ∀ d g, d ≠ d0 → t' d = some g → t' d = t d ∨ d = (recv g).opposite) :
    Oriented t' d0 := by
  refine ⟨h0, fun d g hd hg => ?_⟩
  rcases h d g hd hg with he | he
  · exact ht.2 d g hd (he ▸ hg)
  · exact he

theorem anti_of {xs : List Pt} (h : antiB xs = true) (i : Nat) (hi : i + 1 < xs.length) :
    toward (ptD xs i) (ptD xs (i + 1)) = (edgeRecv xs i).opposite := by
  unfold antiB at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true this

theorem ptD_eq (xs : List Pt) (i : Nat) (hi : i < xs.length) : ptD xs i = xs[i] := by
  unfold ptD
  rw [List.getD_eq_getElem]

open Tile.Construction.Passes.Fan.Route (serialTile point prior tailPoints lowerPoints headPoints headTile forkBay tailForkTile middleForkTile)

theorem point_eq (xs : List Pt) (i : Fin xs.length) : point xs i = ptD xs i.val :=
  (ptD_eq xs i.val i.isLt).symm

/-- **Every serial row is oriented at the face toward its predecessor.** -/
theorem serial_oriented (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hanti : antiB xs = true)
    (hin0 : recv incoming = toward (ptD xs 0) producer)
    (hedge : ∀ k, recv (edge k) = edgeRecv xs k)
    (hfin : ∀ d g, finalPort = some (d, g) → d = (recv g).opposite) :
    Oriented (serialTile xs producer incoming edge finalPort i)
      (toward (point xs i) (prior xs producer i)) := by
  constructor
  · refine ⟨if i.val = 0 then incoming else edge (i.val - 1), by simp [serialTile], ?_⟩
    by_cases h0 : i.val = 0
    · rw [if_pos h0, hin0, point_eq, h0]
      simp [prior, h0]
    · rw [if_neg h0, hedge, point_eq]
      have hp : prior xs producer i = ptD xs (i.val - 1) := by
        simp only [prior, if_neg h0]
        exact point_eq xs _
      rw [hp, edgeRecv, Nat.sub_add_cancel (by omega)]
  · intro d g hd h
    simp only [serialTile] at h
    rw [if_neg hd] at h
    split at h
    · rename_i hout
      split at hout
      · rename_i hlt
        cases hout
        split_ifs at h with hd2
        cases h
        rw [hd2, hedge, point_eq, point_eq]
        exact anti_of hanti i.val hlt
      · split_ifs at h with hd2
        cases h
        exact hd2.trans (hfin _ _ hout)
    · simp at h

theorem antiB_tail : antiB (tailPoints 31) = true := by decide +kernel

theorem antiB_lower (first : Bool) : antiB (lowerPoints first 31) = true := by
  cases first <;> decide +kernel

theorem antiB_head : antiB (headPoints (-1)) = true := by decide +kernel

theorem tail_in0 : toward (ptD (tailPoints 31) 0) (31, 1, 0) = ym := by decide +kernel

theorem lower_in0 (first : Bool) : toward (ptD (lowerPoints first 31) 0) (31, 8, 5) = zp := by
  cases first <;> decide +kernel

theorem head_in0 : toward (ptD (headPoints (-1)) 0) (-1, 8, 5) = zm := by decide +kernel

theorem headBayB_true : headBayB = true := by decide +kernel

open Tile.Construction.Passes.Fan.StructuralRouteRoles (Role roleTile)

theorem head_oriented (p : Parity) (i : Fin (headPoints (-1)).length) :
    Oriented (headTile p (-1) i)
      (toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i)) := by
  have hb := serial_oriented (headPoints (-1)) (-1, 8, 5) (.route p .upperStart)
    (fun k => .route p (.headEdge k)) none i antiB_head (by rw [head_in0]; rfl)
    (fun _ => rfl) (by intro d g h; cases h)
  have hbay : ∀ k, forkBay (-1) (point (headPoints (-1)) i) = some k →
      toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i) ≠ zp := by
    intro k hk
    have h := List.all_eq_true.mp headBayB_true i.val (List.mem_range.mpr i.isLt)
    rw [point_eq] at hk ⊢
    rw [hk] at h
    have hp : prior (headPoints (-1)) (-1, 8, 5) i =
        (if i.val = 0 then (-1, 8, 5) else ptD (headPoints (-1)) (i.val - 1)) := by
      unfold prior
      split_ifs
      · rfl
      · exact point_eq _ _
    rw [hp]
    exact of_decide_eq_true h
  apply patch_oriented hb
  · obtain ⟨g, hg, hr⟩ := hb.1
    refine ⟨g, ?_, hr⟩
    simp only [headTile]
    split_ifs with hz
    · split
      · rename_i k hk
        exact absurd hz (hbay k hk)
      · exact hg
    · exact hg
  · intro d g _ h
    simp only [headTile] at h ⊢
    split_ifs at h ⊢ with hz
    · split at h
      · cases h; right; rw [hz]; rfl
      · left; rfl
    · left; rfl

/-- **Every release-route role is oriented.** -/
theorem role_oriented (p : Parity) (r : Role) : ∃ d0, Oriented (roleTile p r) d0 := by
  cases r with
  | tail i =>
      exact ⟨_, serial_oriented (tailPoints 31) (31, 1, 0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i antiB_tail
        (by rw [tail_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | tailFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .tailFork = tile3 xp (.route p .tailFork) zm (.route p (.lowerStart true))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | lowerFirst i =>
      exact ⟨_, serial_oriented (lowerPoints true 31) (31, 8, 5) (.route p (.lowerStart true))
        (fun k => .route p (.lowerEdge true k)) (some (xm, .west p .entrance)) i (antiB_lower true)
        (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | lowerMiddle i =>
      exact ⟨_, serial_oriented (lowerPoints false 31) (31, 8, 5) (.route p (.lowerStart false))
        (fun k => .route p (.lowerEdge false k)) (some (xm, .west p .entrance)) i
        (antiB_lower false) (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | west i =>
      refine ⟨xp, ?_⟩
      have : roleTile p (.west i) = tile2 xp (.west p (westIncoming i)) xm
          (.west p (westOutgoing i)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl
  | middleFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .middleFork = tile3 xp (.west p .arrive) zm (.route p (.lowerStart false))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | head i => exact ⟨_, head_oriented p i⟩
  | gate bay =>
      refine ⟨zm, ?_⟩
      have : roleTile p (.gate bay) = tile2 zm (.gateWire p bay) zp (.bfLaunch (!p)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl

section Station

open Tile.Construction.Passes.Fan.StructuralReader (readerTile readerPiece)

open Tile.Construction.Passes.Fan.StructuralGuide (guideTile guidePiece thisPoint prevPoint nextPoint)

open Tile.Construction.Passes.Fan.Station

theorem reader_oriented (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) : ∃ d0,
        Oriented (readerTile p s b r) d0 := by
  cases r with
  | lu => exact ⟨zm, tile2_oriented zm (.north (.lo p s 3)) xp (.north (.ln p s 0)) rfl rfl⟩
  | ln => exact ⟨xm, tile2_oriented xm (.north (.ln p s 0)) xp (.north (.ln p s 1)) rfl rfl⟩
  | pb => exact ⟨xm, tile2_oriented xm (.north (.ln p s 1)) zm (.north (.bi p s)) rfl rfl⟩
  | bl => exact ⟨zp, tile2_oriented zp (.north (.bi p s)) xp (.north (.cp p s)) rfl rfl⟩
  | en => exact ⟨xm, tile3_oriented xm (.north (.cp p s)) ym (.north (.branch p s false))
      yp (.north (.branch p s true)) rfl rfl rfl⟩
  | branch =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.branch p s false)) xm (.north (.q p s false))
          rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.branch p s true)) xm (.north (.q p s true))
          rfl rfl⟩
  | branchBack =>
      cases b
      · exact ⟨xp, tile2_oriented xp (.north (.q p s false)) ym (.north (.d p s false)) rfl rfl⟩
      · exact ⟨xp, tile2_oriented xp (.north (.q p s true)) yp (.north (.d p s true)) rfl rfl⟩
  | branchLow =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.d p s false)) xm (.north (.sa p s false)) rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.d p s true)) xm (.north (.sa p s true)) rfl rfl⟩

theorem readerPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ readerPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  exact reader_oriented p s b r

theorem guideB_true : guideB = true := by decide +kernel

theorem recv_guide (p : Parity) (q : State) (g : GuidePort) :
    recv (.guide p q g) = recv (.guide false .dead g) := by
  cases g <;> rfl

theorem guide_oriented (p : Parity) (q : State) (i : Fin 63) :
    Oriented (guideTile p q i) (toward (thisPoint i) (prevPoint i)) := by
  have h := List.all_eq_true.mp guideB_true i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : guideTile p q i = tile2 (toward (thisPoint i) (prevPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.incoming i))
          (toward (thisPoint i) (nextPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.outgoing i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_guide]; exact h.1.symm) (by rw [recv_guide]; exact h.2)

theorem guidePiece_oriented (p : Parity) (q : State) :
    ∀ x ∈ guidePiece p q, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, guide_oriented p q i⟩

theorem recv_exc (p : Parity) (s : State) (b : Bool) (g : ExcursionPort) :
    recv (.excursion p s b g) = recvExc (output s b) g := by
  cases g <;> rfl

theorem excB_true : ∀ w, excB w = true := by decide +kernel

theorem exc_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
        (output s b)).length) :
    ∃ d0, Oriented (Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i) d0 := by
  have h := List.all_eq_true.mp (excB_true (output s b)) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
    (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i), ?_⟩
  have ht : Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i =
      tile2 (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.incoming i))
        (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing (output s b)
            i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_exc]; exact h.1.symm) (by rw [recv_exc]; exact h.2)

theorem excPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b, ∃ d0,
        Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact exc_oriented p s b i

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pos] using congrFun h 0
  · simpa [pos] using congrFun h 1
  · simpa [pos] using congrFun h 2

open Tile.Construction.Passes.Fan.StructuralStore (storeX sourceStoreY sourceStartY northRunCount rawStorePiece startTile startSecondTile bridgeStartTile northCornerTile northRunTile evenTerminal oddTerminal transitionOf)

/-- The four patches of a changed store cell. -/
theorem changedStore_cases (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) :
    (¬ (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp) ∧
      ¬ (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = xp) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm) ∧
      changedStoreTile p s b q t e = t e) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 false))) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 true))) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ changedStoreTile p s b q t e = none) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm ∧
      changedStoreTile p s b q t e = some (.excursion p s b .entrance)) := by
  unfold changedStoreTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

/-- The changed store tile at a raw store cell other than the excursion cell. -/
theorem changed_store_oriented (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d0 : Direction 3) (ht : Oriented t d0)
    (h1 : q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 → d0 ≠ yp)
    (h2 : q = pos (storeX p) (sourceStoreY (output s b).1) 2 → d0 = ym)
    (h3 : q ≠ pos 2 (sourceStoreY (output s b).1) 0) :
    Oriented (changedStoreTile p s b q t) d0 := by
  apply patch_oriented ht
  · rcases changedStore_cases p s b q t d0 with ⟨-, -, -, -, h⟩ | ⟨hq, he, -⟩ | ⟨-, he, h⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · rw [h]; exact ht.1
    · exact absurd he (h1 hq)
    · exact ⟨_, h, by rw [he]; rfl⟩
    · exact absurd hq h3
    · exact absurd hq h3
  · intro d g hd hg
    rcases changedStore_cases p s b q t d with ⟨-, -, -, -, h⟩ | ⟨-, he, h⟩ | ⟨hq, he, -⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · exact Or.inl h
    · rw [h] at hg; cases hg; right; rw [he]; rfl
    · exact absurd (he.trans (h2 hq).symm) hd
    · exact absurd hq h3
    · exact absurd hq h3

/-- The changed excursion-entry cell of the store. -/
theorem store_last_oriented (p : Parity) (s : State) (b : Bool) (g₁ gx : Label)
    (hg₁ : recv g₁ = zp) :
    Oriented (changedStoreTile p s b (pos 2 (sourceStoreY (output s b).1) 0)
      (tile2 zp g₁ xp gx)) zp := by
  have hz1 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hz2 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hzx : (zp : Direction 3) ≠ xp := by decide
  have hzz : (zp : Direction 3) ≠ zm := by decide
  refine ⟨⟨g₁, ?_, hg₁⟩, ?_⟩
  · simp [changedStoreTile, hz1, hz2, hzx, hzz, tile2]
  · intro d g hd hg
    rcases changedStore_cases p s b (pos 2 (sourceStoreY (output s b).1) 0) (tile2 zp g₁ xp gx) d
      with ⟨-, -, c3, -, h⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨-, h⟩ | ⟨-, he, h⟩
    · rw [h] at hg
      have hx : d ≠ xp := fun hx => c3 ⟨rfl, hx⟩
      simp only [tile2, if_neg hd, if_neg hx] at hg
      cases hg
    · exact absurd hq hz1
    · exact absurd hq hz2
    · rw [h] at hg; cases hg
    · rw [h] at hg; cases hg; rw [he]; rfl

theorem storeY_cases (w : Bool) : sourceStoreY w = 16 ∨ sourceStoreY w = 18 := by
  cases w <;> simp [sourceStoreY]

theorem startY_cases (b : Bool) : sourceStartY b = 3 ∨ sourceStartY b = -1 := by
  cases b <;> simp [sourceStartY]

theorem runCount_eq (b w : Bool) :
    (northRunCount b w : ℤ) = sourceStoreY w - sourceStartY b - 1 := by
  cases b <;> cases w <;> rfl

/-- **Every changed raw store cell is oriented** (except the excursion cell, separately). -/
theorem rawStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, ∃ d0, Oriented (changedStoreTile p s b x.1 x.2) d0 := by
  have hy := storeY_cases (output s b).1
  have hys := startY_cases b
  have hc := runCount_eq b (output s b).1
  intro x hx
  cases p
  · simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil, evenTerminal,
      List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩
  · simp only [rawStorePiece, if_true, oddTerminal, List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ xm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩

theorem nativeStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeStorePiece, List.mem_flatMap] at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hc := rawStore_oriented p s b y hy
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨ym, tile2_oriented ym _ yp _ rfl rfl⟩
    · exact hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hc

open Tile.Construction.Passes.Fan.StructuralReturn (returnPoints returnPoint returnTile)

theorem retB_true : ∀ p w, retB p w = true := by decide +kernel

/-- The four patches of a changed return cell. -/
theorem changedReturn_cases (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (e : Direction 3) :
    (¬ (i.val = 0 ∧ e = xm) ∧ ¬ (i.val = 0 ∧ e = zm) ∧
      ¬ (crossesDown p (output s b).1 i = true ∧ e = ym) ∧
      ¬ (crossesIn p (output s b).1 i = true ∧ e = yp) ∧
      changedReturnTile p s b i e = returnTile p s b i e) ∨
    (i.val = 0 ∧ e = xm ∧ changedReturnTile p s b i e = none) ∨
    (i.val = 0 ∧ e = zm ∧ changedReturnTile p s b i e = some (.excursion p s b .exit)) ∨
    (crossesDown p (output s b).1 i = true ∧ e = ym ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 false))) ∨
    (crossesIn p (output s b).1 i = true ∧ e = yp ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 true))) := by
  unfold changedReturnTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

theorem return_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    ∃ d0, Oriented (changedReturnTile p s b i) d0 := by
  have h := List.all_eq_true.mp (retB_true p (output s b).1) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hA0⟩, hB⟩, hD⟩, hI⟩ := h
  have hout : ∀ d g, d ≠ toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i) →
          returnTile p s b i d = some g →
      d = (recv g).opposite := by
    intro d g hd hg
    simp only [returnTile, if_neg hd] at hg
    split_ifs at hg with hd2
    all_goals first
      | (cases hg; done)
      | (cases hg; rw [hd2, hB]; congr 1; split_ifs <;> first | rfl | (exfalso; simp_all))
  by_cases h0 : i.val = 0
  · refine ⟨zm, ⟨.excursion p s b .exit, ?_, rfl⟩, ?_⟩
    · rcases changedReturn_cases p s b i zm with ⟨-, c2, -, -, -⟩ | ⟨-, he, -⟩ | ⟨-, -, h⟩ |
        ⟨-, he, -⟩ | ⟨-, he, -⟩
      · exact absurd ⟨h0, rfl⟩ c2
      · exact absurd he (by decide)
      · exact h
      · exact absurd he (by decide)
      · exact absurd he (by decide)
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨c1, -, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, he, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, -, -⟩
      · rw [h] at hg
        exact hout d g (by rw [hA0 h0]; exact fun hx => c1 ⟨h0, hx⟩) hg
      · rw [h] at hg; cases hg
      · exact absurd he hd
      · rw [h] at hg; cases hg; rw [he]; rfl
      · exact absurd h0 (hI hc).1
  · refine ⟨toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i), ?_⟩
    have hbase : Oriented (returnTile p s b i) (toward (returnPoint p (output s b).1 i)
        (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) :=
      ⟨⟨.north (.returnPath (transition p s b) i.val), by simp [returnTile], by
        exact (hA h0).symm⟩, hout⟩
    apply patch_oriented hbase
    · rcases changedReturn_cases p s b i (toward (returnPoint p (output s b).1 i)
          (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) with
        ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ | ⟨hc, he, -⟩ | ⟨-, he, h⟩
      · rw [h]; exact hbase.1
      · exact absurd hz h0
      · exact absurd hz h0
      · exact absurd he (hD hc)
      · exact ⟨_, h, by rw [he]; rfl⟩
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, he, -⟩
      · exact Or.inl h
      · exact absurd hz h0
      · exact absurd hz h0
      · rw [h] at hg; cases hg; right; rw [he]; rfl
      · exact absurd (he.trans (hI hc).2.symm) hd

theorem nativeReturnPath_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPath, List.mem_flatMap] at hx
  obtain ⟨i, -, hx⟩ := hx
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact return_oriented p s b i
    · exact ⟨yp, tile2_oriented yp _ ym _ rfl rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact return_oriented p s b i

theorem lo_changed_oriented (p : Parity) (s : State) (b : Bool) (g : Label) (hg : recv g = xm)
    (gz : Label) :
    Oriented (changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz)) xm := by
  have hc : changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz) =
      tile2 xm g xp (.guide p (nextState s b) .entrance) := by
    funext e
    unfold changedLoTile tile2
    have d1 : (zp : Direction 3) ≠ xm := by decide
    have d2 : (zp : Direction 3) ≠ xp := by decide
    have d3 : (xp : Direction 3) ≠ xm := by decide
    have d4 : (xp : Direction 3) ≠ zp := by decide
    by_cases h1 : e = zp
    · subst h1; simp [d1, d2]
    · by_cases h2 : e = xp
      · subst h2; simp [d3, d4]
      · simp [h1, h2]
  rw [hc]
  exact tile2_oriented _ _ _ _ hg rfl

theorem nativeReturnPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hx | hx
  · exact nativeReturnPath_oriented p s b x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases p
    · simp only
        [Bool.false_eq_true, ↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.evenLoTail,
        List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl
      · have he : changedLoTile false s b (pos 5 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1))) =
            tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1)) := by
          funext e
          simp [changedLoTile, show pos 5 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · have he : changedLoTile false s b (pos 6 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2))) =
            tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2)) := by
          funext e
          simp [changedLoTile, show pos 6 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩
    · simp only [↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.oddLoTail, List.mem_cons,
        List.not_mem_nil,
        or_false] at hy
      subst hy
      exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩

theorem fork_oriented (p : Parity) (s : State) (b : Bool) :
    Oriented (forkTile p s b) xm := by
  have : forkTile p s b = tile3 xm (.guide p (nextState s b) .fork) zp
      (.north (.lo p (nextState s b) 3)) yp (.resetStart p (resetKey (nextState s b))) := rfl
  rw [this]
  exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl

/-- **Every station row is oriented.** -/
theorem stationPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ stationPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [stationPiece, nativeStationPiece, List.mem_append, List.mem_singleton,
    or_assoc] at hx
  rcases hx with h | h | h | h | h | rfl
  · exact readerPiece_oriented p s b x h
  · exact nativeStore_oriented p s b x h
  · exact excPiece_oriented p s b x h
  · exact nativeReturnPiece_oriented p s b x h
  · exact guidePiece_oriented p _ x h
  · exact ⟨xm, fork_oriented p s b⟩

end Station

/-- **Every tile of the FAN-owned source family is oriented.** -/
theorem own_oriented (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    ∃ d0, Oriented t d0 := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    exact stationPiece_oriented p s b _ hq
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact role_oriented p r

theorem input_spec (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    Oriented t (input t) := by
  classical
  have h := own_oriented t ht
  unfold input
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- A face carrying a label received there is the input. -/
theorem input_of_recv {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {g : Label} (hd : t d = some g) (hr : recv g = d) : d = input t :=
  oriented_unique (input_spec t ht) hd hr

/-- **Typed contact closure inside the FAN-owned family.** A non-input face of `x` carrying `g`
faces, in every own tile `y` carrying `g` on the opposite face, the input of `y`. -/
theorem own_closure {x y : PhysicalTile 3 Label} (hx : x ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (hy : y ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) (d : Direction 3) (g : Label)
    (hxd : x d = some g) (hyd : y d.opposite = some g) (hne : d ≠ input x) :
    d.opposite = input y := by
  have h1 := (input_spec x hx).2 d g hne hxd
  have hr : recv g = d.opposite := by rw [h1, Direction.opposite_opposite]
  exact input_of_recv hy hyd hr

end Tile.Construction.Passes.Fan.Orientation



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

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte NoByte.append noStartIn_of_noByte noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

/-- **Replacing the `FAN` token.** -/
theorem replace_fan (F B F' : String) (w : List Piece) (hw : GoodW w)
    (hF0 : 0 < F.toByteArray.size) (hFb : F.toByteArray[0]'hF0 = 70)
    (hB : 0 < B.utf8ByteSize ∧ NoStartIn B F) :
    (renderW F B w).replace F F' = renderW F' B w := by
  have hFne : F ≠ "" := by
    rintro rfl; simp at hF0
  have hlit : ∀ s, NoByte 70 s → NoStartIn s F := fun s hs =>
    noStartIn_of_noByte hF0 (hFb ▸ hs)
  rw [renderW, replace_chunks F F' hFne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr]
    | bf => simp [pieceStr, ne_of_noStartIn hF0 hB.2]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hF0 (hlit s this.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inl rfl
    | bf => exact Or.inr hB
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.1⟩

/-- **Replacing the `BF` token.** -/
theorem replace_bf (F B B' : String) (w : List Piece) (hw : GoodW w)
    (hB0 : 0 < B.toByteArray.size) (hBb : B.toByteArray[0]'hB0 = 66)
    (hF : 0 < F.utf8ByteSize ∧ NoStartIn F B) :
    (renderW F B w).replace B B' = renderW F B' w := by
  have hBne : B ≠ "" := by
    rintro rfl; simp at hB0
  have hlit : ∀ s, NoByte 66 s → NoStartIn s B := fun s hs =>
    noStartIn_of_noByte hB0 (hBb ▸ hs)
  rw [renderW, replace_chunks B B' hBne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr, ne_of_noStartIn hB0 hF.2]
    | bf => simp [pieceStr]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hB0 (hlit s this.2.2)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inr hF
    | bf => exact Or.inl rfl
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.2⟩

theorem fanTok_facts : ∀ side : Fin 4, ∃ h : 0 < (fanTok side).toByteArray.size,
    (fanTok side).toByteArray[0]'h = 70 := by decide

theorem bfTok_facts : ∀ side : Fin 4, ∃ h : 0 < (bfTok side).toByteArray.size,
    (bfTok side).toByteArray[0]'h = 66 := by decide

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bfTok_chunk : ∀ side : Fin 4, 0 < (bfTok side).utf8ByteSize ∧
    NoStartIn (bfTok side) (fanTok side) ∧ NoStartIn "BF0" (fanTok side) := by decide

theorem fan0_chunk : 0 < "FAN0".utf8ByteSize ∧ ∀ side : Fin 4, NoStartIn "FAN0" (bfTok side) := by
  decide

theorem bf0_chunk : 0 < "BF0".utf8ByteSize ∧ NoStartIn "BF0" "FAN0" := by decide

/-- **The side spelling of a word replaces exactly its tokens.** -/
theorem sideSpell_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Fan.String.sideSpell side (renderW "FAN0" "BF0" w) =
        renderW (fanTok side) (bfTok side) w := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [replace_fan "FAN0" "BF0" ("FAN" ++ toString side.val) w hw (by decide) (by decide)
      bf0_chunk]
  exact replace_bf _ "BF0" ("BF" ++ toString side.val) w hw (by decide) (by decide)
    ⟨(fanTok_chunk side).1, (fanTok_chunk side).2.1⟩

/-- **The reverse replacement recovers the source rendering.** -/
theorem unSide_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    unSide side (renderW (fanTok side) (bfTok side) w) = renderW "FAN0" "BF0" w := by
  obtain ⟨hF0, hFb⟩ := fanTok_facts side
  obtain ⟨hB0, hBb⟩ := bfTok_facts side
  unfold unSide
  rw [replace_fan (fanTok side) (bfTok side) "FAN0" w hw hF0 hFb
      ⟨(bfTok_chunk side).1, (bfTok_chunk side).2.1⟩]
  exact replace_bf "FAN0" (bfTok side) "BF0" w hw hB0 hBb ⟨fan0_chunk.1, fan0_chunk.2 side⟩

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

/-- **Every FAN spelling is the rendering of its word.** -/
theorem spell_eq_word (g : Label) : spell g = renderW "FAN0" "BF0" (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  (dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell, word,
    northWord, baseW, tupW, oneW, routeW, renderW, pieceStr, List.map]) <;>
  apply String.toList_injective <;>
  simp only [ssn, stateName, SR, concat_cons, concat_nil, String.toList_append,
    String.reduceToList, List.cons_append, List.nil_append, List.append_assoc,
    List.append_nil]

theorem NB.app {a b : String} (ha : NB a) (hb : NB b) : NB (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoByte.append ha.2 hb.2⟩

theorem NB_par (p : Parity) : NB (paritySpell p) := by
  cases p <;> exact ⟨by decide, by decide⟩

theorem NB_bit (b : Bool) : NB (bitSpell b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem NB_nat (n : Nat) : NB (toString n) :=
  ⟨noByte_toString 70 (by decide) n, noByte_toString 66 (by decide) n⟩

theorem NB_ite (c : Prop) [Decidable c] {a b : String} (ha : NB a) (hb : NB b) :
    NB (if c then a else b) := by
  split <;> assumption

theorem NB_SR (s : State) : NB (SR s) := NB_nat _

theorem NB_edge (e : StoreEdge) : NB (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by decide⟩

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) : 0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]; omega

theorem good_lit {s : String} (h0 : 0 < s.utf8ByteSize) (h : NB s) : GoodP (.lit s) :=
  ⟨h0, h.1, h.2⟩

theorem good_cons_lit {s : String} {w : List Piece} (h0 : 0 < s.utf8ByteSize) (h : NB s)
    (hw : GoodW w) : GoodW (.lit s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact good_lit h0 h
  · exact hw x hx

theorem good_cons_fan {w : List Piece} (hw : GoodW w) : GoodW (.fan :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_cons_bf {w : List Piece} (hw : GoodW w) : GoodW (.bf :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

/-- **No literal piece of a FAN word has an `F` or a `B` byte.** -/
theorem word_good (g : Label) : GoodW (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  simp only [word, northWord, baseW, tupW, oneW, routeW] <;> ((
                                                                 repeat (first
                                                                     | exact good_nil
                                                                     | refine good_cons_fan ?_
                                                                     | refine good_cons_bf ?_
                                                                     | (refine good_cons_lit ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide +kernel | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible apply Tile.Construction.Passes.Fan.SpellWord.NB.app
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_par _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_bit _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_nat _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_SR _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_edge _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Fan.SpellWord.NB_ite
                                                                                       | decide +kernel)))); skip]))))

/-- **The side spelling of a FAN label is the side rendering of its word.** -/
theorem labelName_eq_word (side : Fin 4) (g : Label) :
    Tile.Construction.Passes.Fan.String.labelName side g =
        renderW (fanTok side) (bfTok side) (word g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName
  rw [spell_eq_word]
  exact sideSpell_word side _ (word_good g)

/-- **The reverse replacement recovers the source spelling.** -/
theorem unSide_labelName (side : Fin 4) (g : Label) :
    unSide side (Tile.Construction.Passes.Fan.String.labelName side g) = spell g := by
  rw [labelName_eq_word, unSide_word side _ (word_good g), spell_eq_word]

/-- **Equal side spellings have equal source spellings.** -/
theorem labelName_eq_spell (side : Fin 4) {g g' : Label}
    (h : Tile.Construction.Passes.Fan.String.labelName side g =
        Tile.Construction.Passes.Fan.String.labelName side g') : spell g = spell g' := by
  rw [← unSide_labelName side g, ← unSide_labelName side g', h]

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

open Tile.Construction.Passes.Fan.SpellWord (ssn)

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

section Peel

end Peel

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fan.OpenFaces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OpenFaces

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Driver

/-- The first LU tile can expose a shared source label only on its occupied
back face, and then only in the header state. -/
theorem first_lu_shared_only_back
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : ((fanDriver p).first s b).2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ e = zm := by
  by_cases he : e = zm
  · subst e
    simp [fanDriver, readerTile, zm, xp] at hface
    subst g
    cases s <;> simp [SharedStationLabel] at hshared ⊢
  · by_cases hx : e = xp
    · subst e
      simp [fanDriver, readerTile, zm, xp] at hface
      subst g
      simp [SharedStationLabel] at hshared
    · simp [fanDriver, readerTile, he, hx] at hface

/-- Across all eight reader roles, the only shared-label occurrence is the
header LU's back face. -/
theorem reader_shared_only_header_lu
    (p : Parity) (s : State) (b : Bool)
    (r : Role) (e : Direction 3) (g : Label)
    (hface : readerTile p s b r e = some g)
    (hshared : SharedStationLabel g) :
    r = .lu ∧ s = .header ∧ e = zm := by
  cases r with
  | lu =>
      have hfirst : ((fanDriver p).first s b).2 e = some g := by
        cases b <;> simpa [fanDriver, readerTile] using hface
      have h := first_lu_shared_only_back p s b e g hfirst hshared
      exact ⟨rfl,h.1,h.2⟩
  | ln =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | pb =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | bl =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | en =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branch =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchBack => simp [readerTile] at hface; split_ifs
                      at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchLow => simp [readerTile] at hface; split_ifs
                  at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]

/-- The reader prefix has a unique shared-label occurrence: its first LU
move in the header state, queried from the back. -/
theorem readerPiece_shared_only_first
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ readerPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ m = (fanDriver p).first s b ∧ e = zm := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  have ht : readerTile p s b r e = some g := by
    rw [← congrArg Prod.snd hr] at hface
    exact hface
  obtain ⟨hrlu, hs, he⟩ := reader_shared_only_header_lu p s b r e g ht hshared
  subst r
  refine ⟨hs, ?_, he⟩
  rw [← hr]
  cases b <;> rfl

/-- The source FAN transition never returns to the header control state. -/
theorem nextState_ne_header (s : State) (b : Bool) :
    nextState s b ≠ .header := by
  cases s <;> cases b <;>
    simp [nextState, step] <;>
    split_ifs <;> simp_all

theorem guideTile_private
    (p : Parity) (s : State) (i : Fin 63)
    (e : Direction 3) (g : Label)
    (hface : guideTile p s i e = some g) : FanStationPrivate g := by
  intro hs
  simp [guideTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem excursionTile_private
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (e : Direction 3) (g : Label)
    (hface : excursionTile p s b i e = some g) : FanStationPrivate g := by
  intro hs
  simp [excursionTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem forkTile_private
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : forkTile p s b e = some g) : FanStationPrivate g := by
  intro hs
  simp [forkTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel, nextState_ne_header]

theorem guidePiece_private
    (p : Parity) (s : State) (m : PhysicalMove 3 Label)
    (hm : m ∈ guidePiece p s)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : guideTile p s i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact guideTile_private p s i e g ht

theorem excursionPiece_private
    (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label)
    (hm : m ∈ excursionPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : excursionTile p s b i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact excursionTile_private p s b i e g ht

theorem tile2_private (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : FanStationPrivate g₁) (h₂ : FanStationPrivate g₂) :
    PrivateTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hface
  simp [tile2] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    assumption

theorem startTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startTile p s b) := by
  cases p <;> exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem startSecondTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startSecondTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem bridgeStartTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (bridgeStartTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northCornerTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (northCornerTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northRunTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    PrivateTile (northRunTile p s b i) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem evenTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem oddTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem rawStorePiece_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece p s b, PrivateTile m.2 := by
  cases p
  · simp [rawStorePiece, startTile_private, bridgeStartTile_private,
      northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private false s b i
    · exact evenTerminal_private false s b (a, t) h
  · simp [rawStorePiece, startTile_private, startSecondTile_private,
      bridgeStartTile_private, northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private true s b i
    · exact oddTerminal_private true s b (a, t) h

theorem storeBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (storeBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem changedStoreTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedStoreTile p s b q t) := by
  intro e g hface
  simp only [changedStoreTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeStorePiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeStorePiece] at hm
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hm
  have ht : PrivateTile t := rawStorePiece_private p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact storeBridge_private p s b e g hface
    · have hf : changedStoreTile p s b q t e = some g := by
        simpa only [hbridge] using hface
      exact changedStoreTile_private p s b q t ht e g hf
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact changedStoreTile_private p s b q t ht e g hface

theorem returnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (returnTile p s b i) := by
  intro e g hface
  simp [returnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [FanStationPrivate, SharedStationLabel]

theorem changedReturnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (changedReturnTile p s b i) := by
  intro e g hface
  simp only [changedReturnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact returnTile_private p s b i e g hface

theorem returnBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (returnBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem nativeReturnPath_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPath p s b, PrivateTile m.2 := by
  intro m hm
  simp only [nativeReturnPath] at hm
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hm
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact changedReturnTile_private p s b i
    · exact returnBridge_private p s b
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact changedReturnTile_private p s b i

theorem next_lo_private (p : Parity) (s : State) (b : Bool)
    (level : Nat) :
    FanStationPrivate (.north (.lo p (nextState s b) level)) := by
  intro hs
  have hn := nextState_ne_header s b
  cases hq : nextState s b <;>
    simp [SharedStationLabel, hq] at hs <;>
    exact hn hq

theorem evenLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals exact tile2_private _ _ _ _ (next_lo_private p s b _) (next_lo_private p s b _)

theorem oddLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact tile2_private _ _ _ _
    (next_lo_private p s b _) (next_lo_private p s b _)

theorem changedLoTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedLoTile p s b q t) := by
  intro e g hface
  simp only [changedLoTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeReturnPiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeReturnPiece, List.mem_append] at hm
  rcases hm with hpath | htail
  · exact nativeReturnPath_private p s b m hpath e g hface
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : PrivateTile t := by
      cases p
      · exact evenLoTail_private false s b (q, t) (by simpa using hraw)
      · exact oddLoTail_private true s b (q, t) (by simpa using hraw)
    exact changedLoTile_private p s b q t ht e g hface

/-- Every nonblank source station face is FAN-private, except the header LU
back face carrying the shared FUP entry label. -/
theorem station_face_private_or_entry
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g ∨
      (s = .header ∧ m = (fanDriver p).first s b ∧ e = zm ∧
        g = .north (.lo p .header 3)) := by
  unfold stationPiece at hm
  rcases List.mem_append.mp hm with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hfront | hexcursion
        · rcases List.mem_append.mp hfront with hreader | hstore
          · by_cases hp : FanStationPrivate g
            · exact Or.inl hp
            · have hs : SharedStationLabel g := not_not.mp hp
              obtain ⟨hstate, hfirst, hback⟩ :=
                readerPiece_shared_only_first p s b m hreader e g hface hs
              right
              refine ⟨hstate, hfirst, hback, ?_⟩
              rw [hfirst, hstate, hback] at hface
              simpa [fanDriver, readerTile, zm, xp] using hface.symm
          · exact Or.inl (nativeStorePiece_private p s b m hstore e g hface)
        · exact Or.inl (excursionPiece_private p s b m hexcursion e g hface)
      · exact Or.inl (nativeReturnPiece_private p s b m hreturn e g hface)
    · exact Or.inl (guidePiece_private p (nextState s b) m hguide e g hface)
  · have hm' : m = (pos 31 1 0, forkTile p s b) :=
      List.mem_singleton.mp hfork
    subst m
    exact Or.inl (forkTile_private p s b e g hface)

end Tile.Construction.Passes.Fan.OpenFaces



end

-- source: Tile.Construction.Passes.Fan.J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory (canonicalFanFamily)

noncomputable section

theorem refFanS_tileSet : refFanS.tileSet = canonicalFanFamily.stock := rfl

theorem refFanS_pos : ∀ g, 0 < refFanS.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

open Tile.Construction.Passes.Fan.Driver (fanDriver)

end

end Tile.Construction.Passes.Fan.J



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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

theorem refS_stock : refS.tileSet =
    Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock :=
  Tile.Construction.Passes.Fan.J.refFanS_tileSet

theorem refS_pos : ∀ g, 0 < refS.glue.strength g := Tile.Construction.Passes.Fan.J.refFanS_pos

section Root

variable (root : Root)

attribute [local irreducible] FCh

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms HeaderLabel.fan_header_label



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

theorem labelName_fan (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885) :
    Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanEven s ∨
        Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanOdd s := by
  unfold Tile.Construction.Passes.Fup.String.labelName
  rcases hc with h | h
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr (by rw [if_neg (by omega), if_pos h])

attribute [local irreducible] E N starInventory

end Tile.Construction.Passes.Fup.Contact



end

-- source: Tile.Construction.Orientation.Fan
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne labelName_injective)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

theorem fanTile_face (s : Fin 4) (t : PhysicalTile 3 Label) (d : Direction 3) :
    fanTile s t (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d) =
      (t d).map fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g) := by
  unfold fanTile
  rw [tile_face]
  change ((t d).map (Tile.Construction.Passes.Fan.String.labelName s)).map _ = _
  rw [Option.map_map]
  rfl

/-- **Every tile of the installed FAN family of side `s` is `fanTile s t`, `t` FAN-owned.** -/
theorem mem_fan_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fan s)).stock) :
    ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = fanTile s t := by
  change u ∈ (Tile.Construction.Passes.Fan.String.family s).stock at hu
  obtain ⟨w, hw, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_family_iff s u).mp hu
  obtain ⟨t, ht, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_sourceFamily_iff s w).mp hw
  exact ⟨t, ht, rfl⟩

theorem labelName_fanHead (s : Fin 4) (g : Label) (hg : isBF g = false) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (fanTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.true_eq_false] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.northWord,
        Tile.Construction.Passes.Fan.SpellWord.baseW,
      Tile.Construction.Passes.Fan.SpellWord.tupW, Tile.Construction.Passes.Fan.SpellWord.oneW,
          Tile.Construction.Passes.Fan.SpellWord.routeW,
      Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
          Tile.Construction.Passes.Fan.SpellWord.pieceStr,
      Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem labelName_bfHead (s : Fin 4) (g : Label) (hg : isBF g = true) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (bfTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.false_eq_true] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
      Tile.Construction.Passes.Fan.SpellWord.pieceStr,
          Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem tok_apart : ∀ s s' : Fin 4, s ≠ s' → Apart (fanTok s) (fanTok s') ∧
    Apart (bfTok s) (bfTok s') := by
  decide +kernel

theorem fan_bf_apart : ∀ s s' : Fin 4, Apart (fanTok s) (bfTok s') ∧
    Apart (bfTok s) (fanTok s') := by
  decide +kernel

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

/-- **A framed FAN side spelling determines the side and the typed label.** -/
theorem framed_inj {s s' : Fin 4} {g g' : Label}
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
        (Tile.Construction.Passes.Fan.String.labelName s g) =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s')
          (Tile.Construction.Passes.Fan.String.labelName s' g')) :
    s = s' ∧ g = g' := by
  by_cases hs : s = s'
  · subst hs
    exact ⟨rfl, labelName_injective s (Tile.Construction.Frames.Frozen.label_injective _ h)⟩
  · exfalso
    obtain ⟨T, r, hr, hT⟩ := head_or s g
    obtain ⟨T', r', hr', hT'⟩ := head_or s' g'
    rw [hr, hr'] at h
    unfold Tile.Construction.Frames.Frozen.label at h
    simp only [String.append_assoc] at h
    have h2 := (String.append_right_inj _).mp h
    have hA : Apart T T' := by
      rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hT' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (tok_apart s s' hs).1
      · exact (fan_bf_apart s s').1
      · exact (fan_bf_apart s s').2
      · exact (tok_apart s s' hs).2
    exact apart_ne hA _ _ h2

theorem fanTok_lit (s : Fin 4) (r : String) :
    "c43-r1-" ++ (fanTok s ++ r) = "c43-r1-FAN" ++ (toString s.val ++ r) := by
  simp only [fanTok, ← String.append_assoc, String.reduceAppend]

/-- FAN-token labels lie in the FAN namespace `HA`. -/
theorem headIn_HA (s : Fin 4) (g : Label) (hg : isBF g = false) (j : Fin 4) :
    HeadIn Tile.Construction.Family.FNs.HA (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fan.String.labelName s g)) := by
  obtain ⟨r, hr⟩ := labelName_fanHead s g hg
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hr, fanTok_lit, String.append_assoc,
      String.toList_append]
  exact List.prefix_append _ _

theorem serial_label {xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {incoming : Label} {edge : Nat → Label} {finalPort : Option (Direction 3 × Label)}
    {i : Fin xs.length} {e : Direction 3} {g : Label}
    (h : Tile.Construction.Passes.Fan.Route.serialTile xs producer incoming edge finalPort i e =
        some g) :
    g = incoming ∨ (∃ k, g = edge k) ∨ ∃ d, finalPort = some (d, g) := by
  simp only [Tile.Construction.Passes.Fan.Route.serialTile] at h
  by_cases h1 : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.Route.point xs i)
      (Tile.Construction.Passes.Fan.Route.prior xs producer i)
  · rw [if_pos h1] at h
    cases h
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [if_neg h1] at h
    split at h
    · rename_i hout
      split at hout
      · cases hout
        split_ifs at h
        cases h
        exact Or.inr (Or.inl ⟨_, rfl⟩)
      · split_ifs at h
        cases h
        exact Or.inr (Or.inr ⟨_, hout⟩)
    · simp at h

theorem role_shared (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role)
    (d : Direction 3) (g : Label)
    (h : Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p r d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) : ∃ q, g = .bfLaunch q := by
  cases r with
  | tail i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | tailFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | lowerFirst i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | lowerMiddle i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | west i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | middleFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | head i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.headTile] at h
      split_ifs at h
      · split at h
        · cases h; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
        · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · cases hd'
      · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · cases hd'
  | gate k =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, gateTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))

/-- **Shared labels in a FAN-owned tile**: the FUP entry header label, only on `zm`, or the gate's
BF launch. -/
theorem own_shared (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (d : Direction 3) (g : Label) (hd : t d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) :
    (d = zm ∧ ∃ q, g = .north (.lo q .header 3)) ∨ ∃ q, g = .bfLaunch q := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry p s b (q, t) hq d g
        hd with
      hp | ⟨-, -, hdz, hg⟩
    · exact absurd hs hp
    · exact Or.inl ⟨hdz, p, hg⟩
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Or.inr (role_shared p r d g hd hs)

theorem shared_header (q : Parity) :
    Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel (.north (.lo q .header 3)) := trivial

theorem shared_of_isBF {g : Label} (h : isBF g = true) :
    Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g := by
  cases g <;> first | trivial | simp [isBF] at h

/-- The header label in a FAN-owned tile is on its input. -/
theorem header_input {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {q : Parity} (hd : t d = some (.north (.lo q .header 3))) :
    d = Tile.Construction.Passes.Fan.Orientation.input t := by
  rcases own_shared t ht d _ hd (shared_header q) with ⟨hz, -⟩ | ⟨q', hq'⟩
  · subst hz
    exact Tile.Construction.Passes.Fan.Orientation.input_of_recv ht hd rfl
  · cases hq'

/-- A FUP face label in the FAN namespace is a framed FAN header label of the same side. -/
theorem fup_fan_label {s s' : Fin 4} {k : Nat} {e : Direction 3} {g : Label}
    (hg : isBF g = false)
    (h : Tile.Construction.Passes.Fup.Contact.fupTile s' k e =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g))) :
    s' = s ∧ ∃ q, g = .north (.lo q .header 3) := by
  rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at h
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  by_cases hfan : c.val = 7884 ∨ c.val = 7885
  · have hq : ∃ q : Parity, Tile.Construction.Passes.Fup.String.labelName s' c =
        Tile.Construction.Passes.Fan.String.labelName s' (.north (.lo q .header 3)) := by
      rcases Tile.Construction.Passes.Fup.Contact.labelName_fan s' c hfan with h1 | h1
      · exact
          ⟨false, by rw [h1, Tile.Construction.Passes.Fan.Links.HeaderLabel.fan_header_label]; rfl⟩
      · exact
          ⟨true, by rw [h1, Tile.Construction.Passes.Fan.Links.HeaderLabel.fan_header_label]; rfl⟩
    obtain ⟨q, hq⟩ := hq
    rw [hq] at hxl
    obtain ⟨h1, h2⟩ := framed_inj (s := s') (hxl.trans rfl)
    exact ⟨h1, q, h2.symm⟩
  · exfalso
    have hl : Tile.Construction.Passes.Fup.String.labelName s' c = "c43-r1-FUP" ++
        (Tile.Construction.Passes.Fup.String.sideText s' ++ ":" ++
        Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
      unfold Tile.Construction.Passes.Fup.String.labelName
          Tile.Construction.Passes.Fup.String.fupPrefix
      rw [if_neg (fun h => hfan (Or.inl h)), if_neg (fun h => hfan (Or.inr h))]
      simp only [String.append_assoc]
    obtain ⟨r, hr⟩ := labelName_fanHead s g hg
    rw [hl, hr, fanTok_lit] at hxl
    unfold Tile.Construction.Frames.Frozen.label at hxl
    simp only [String.append_assoc] at hxl
    exact apart_ne (by decide +kernel) _ _ hxl

theorem turn_symm_opp (j : Fin 4) (d : Direction 3) :
    (turnJ j).symm (turnJ j d).opposite = d.opposite := by
  rw [← turnJ_opp, Equiv.symm_apply_apply]

/-- **The FAN contact law, every side and every FAN-owned tile.** -/
theorem fan_case (s : Fin 4) (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (hmem : fanTile s t ∈ starInventory.stock) : Case (.fan s t ht hmem) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (fanTile s t)
      u e at hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d = e :=
    ⟨(turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)).symm e, Equiv.apply_symm_apply _ _⟩
  rw [fanTile_face] at hX
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hX
  by_cases hdi : d = Tile.Construction.Passes.Fan.Orientation.input t
  · exact Or.inl (by rw [hdi]; rfl)
  cases hbf : isBF g
  · rcases Tile.Construction.Family.FNs.fanNs_owner u hu _ _ hT (headIn_HA s g hbf _) with ⟨s'', hs''⟩ | ⟨s', hs'⟩
    · exfalso
      obtain ⟨k, -, rfl⟩ := Tile.Construction.Passes.Fup.Contact.mem_fup_stock s'' u hs''
      obtain ⟨-, q, rfl⟩ := fup_fan_label hbf hT
      exact hdi (header_input ht hg)
    · obtain ⟨t', ht', rfl⟩ := mem_fan_stock s' u hs'
      obtain ⟨d', hd'⟩ : ∃ d', turnJ (Tile.Construction.Passes.Fan.String.outerFrame s') d' =
          (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d).opposite :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      rw [← hd', fanTile_face] at hT
      obtain ⟨g', hg', hgl⟩ := Option.map_eq_some_iff.mp hT
      obtain ⟨rfl, rfl⟩ := framed_inj hgl.symm
      have hdd : d' = d.opposite := by
        rw [← turn_symm_opp (Tile.Construction.Passes.Fan.String.outerFrame s) d, ← hd',
            Equiv.symm_apply_apply]
      subst hdd
      have hcl := Tile.Construction.Passes.Fan.Orientation.own_closure ht ht' d g hg hg' hdi
      refine Or.inr (Or.inl ⟨.fan s t' ht' hu, rfl, ?_⟩)
      change (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d).opposite =
        turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
            (Tile.Construction.Passes.Fan.Orientation.input t')
      rw [← turnJ_opp, hcl]
  · rcases own_shared t ht d g hg (shared_of_isBF hbf) with ⟨-, q, rfl⟩ | ⟨q, rfl⟩
    · simp [isBF] at hbf
    · exact Or.inr (Or.inr ⟨s, q, hT⟩)

end Tile.Construction.Orientation.Fan



end

-- source: Tile.Construction.Passes.Fan.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem render_face (side : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Fan.Core.Label)
    (d : Direction 3) :
    Dispatch.fanTile side t (Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame side) d) =
      (t d).map (fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame side)
          (Tile.Construction.Passes.Fan.String.labelName side g)) :=
  Tile.Construction.Orientation.Fan.fanTile_face side t d

/-- Whole-inventory contact retains the entire native child tile. The
source-derived absence of a BF launch excludes the external gate branch. -/
theorem native_partner (side : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (owned : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
        (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch t)
    (currentStock : Dispatch.fanTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side t) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input t) :
    ∃ child ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = Dispatch.fanTile side child ∧
      ∃ g, t d = some g ∧ child d.opposite = some g := by
  have contact := Tile.Construction.Orientation.Fan.fan_case side t owned currentStock u
    (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        d) stock positive
  rcases contact with input | ⟨child,tile,_⟩ | ⟨other,q,face⟩
  · exact False.elim (notInput ((Tile.Construction.Family.OwnedFrame.turnJ _).injective input))
  · cases child with
    | fan other child childOwned childStock =>
      change Dispatch.fanTile other child = u at tile
      obtain ⟨label,parentFace,childFace⟩ :=
        Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
      rw [render_face] at parentFace
      obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
      let d' := (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other)).symm
        (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
            side) d).opposite
      have direction : Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other) d' =
          (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
              side) d).opposite :=
        Equiv.apply_symm_apply _ _
      rw [← tile,← direction,render_face] at childFace
      obtain ⟨g',hg',hlabel'⟩ := Option.map_eq_some_iff.mp childFace
      obtain ⟨sameSide,sameLabel⟩ := Tile.Construction.Orientation.Fan.framed_inj
        (hlabel.trans hlabel'.symm)
      subst other
      subst g'
      have dd : d' = d.opposite := by
        apply
            (Tile.Construction.Family.OwnedFrame.turnJ
            (Tile.Construction.Passes.Fan.String.outerFrame side)).injective
        rw [direction,Tile.Construction.Family.OwnedFrame.turnJ_opp]
      rw [dd] at hg'
      exact ⟨child,childOwned,tile.symm,g,hg,hg'⟩
  · obtain ⟨label,parentFace,childFace⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [render_face] at parentFace
    obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    have names := Option.some.inj (childFace.symm.trans face)
    obtain ⟨_,equal⟩ := Tile.Construction.Orientation.Fan.framed_inj (hlabel.trans names)
    subst g
    exact False.elim (noLaunch d q hg)

/-- The original structural singleton is applied to the actual full
native receiver, never to a tile inferred merely from its input label. -/
theorem checked_contact_proof (side : Fin 4) (current next : FMove)
    (owned : current.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch current.2)
    (currentStock : Dispatch.fanTile side current.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side current.2) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current.2) :
    (d = out ∧ u = Dispatch.fanTile side next.2) ∨ nbr current.1 d ∈ past := by
  obtain ⟨child,childOwned,tile,g,parentFace,childFace⟩ :=
    native_partner side current.2 owned noLaunch currentStock u d stock positive notInput
  have childStock : child ∈ Tile.Construction.Passes.Fan.Links.refS.tileSet := by
    rw [Tile.Construction.Passes.Fan.Links.refS_stock,
        Tile.Construction.Passes.Fan.String.own_stock_union_launchers]
    exact Finset.mem_union_left _ childOwned
  have receives : child ∈ indexedIncoming Tile.Construction.Passes.Fan.Links.refS
      (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) current.2 d := by
    rw [indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _),mem_incomingTiles]
    refine ⟨childStock,?_⟩
    rw [parentFace,childFace]
    exact (GluePhysics.bond_pos_iff Tile.Construction.Passes.Fan.Links.refS.glue _ _).mpr
      ⟨g,rfl,rfl,Tile.Construction.Passes.Fan.Links.refS_pos g⟩
  by_cases forward : d = out
  · rw [forward,step.2.2.1] at receives
    obtain equal := Finset.mem_singleton.mp receives
    exact Or.inl ⟨forward,tile.trans (congrArg (Dispatch.fanTile side) equal)⟩
  · rcases step.2.2.2 d forward with blocked | empty
    · exact Or.inr blocked
    · rw [empty] at receives
      simpa using receives

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

attribute [local irreducible] NativeSteps RouteOK
  Tile.Construction.Passes.Fan.Route.lowerPoints Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute
  Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat

attribute [local irreducible] resetNative nativeSource

end

end Tile.Construction.Passes.Fan.Registration



end

section
open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan
  Tile.Construction.Passes.Fan.Registration Tile.ATAM Tile.Geometry Tile.Simulation
  Tile.Checker.FiniteSingletonTrace Tile.Construction.Tower.History
  Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain
  Tile.Construction.Tower.BirthStep Tile.Construction.Passes.Cbp.Adm0
  Tile.Construction.Passes.Cbp.Adm0.SourceMaterial Tile.Construction.Passes.Cbp.MaterialStep
  Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter) in
set_option linter.constructorNameAsVariable false in
theorem solution :
    ∀ (side : Fin 4) (current next : FMove)
    (owned : current.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch current.2)
    (currentStock : Dispatch.fanTile side current.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side current.2) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current.2),
    (d = out ∧ u = Dispatch.fanTile side next.2) ∨ nbr current.1 d ∈ past :=
  @Tile.Construction.Passes.Fan.Registration.checked_contact_proof
end
