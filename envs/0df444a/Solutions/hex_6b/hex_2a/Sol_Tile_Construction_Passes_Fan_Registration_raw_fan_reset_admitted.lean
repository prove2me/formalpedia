-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.Registration.raw_fan_reset_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:01:01.67631+00:00
-- url     : https://prove2.me/submissions/75802eb6-6313-4843-a954-ab4b8eb0b77c

import Definitions.hex_07.hex_37.Def_Tile_Construction_Passes_Fan_ReleaseForkBranch
import Theorems.hex_27.hex_9c.Thm_Tile_Construction_Passes_Fan_Registration_registered_input
import Theorems.hex_a0.hex_70.Thm_Tile_Construction_Passes_Fan_Registration_checked_contact
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_13.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_spell_injective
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
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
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
import Mathlib.Computability.Primrec.List
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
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
import Mathlib.Tactic.IntervalCases
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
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
set_option linter.constructorNameAsVariable false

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

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A blank face admits nothing.** -/
theorem incomingTiles_of_blank {S : System d Label}
    {u : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro t _
  simp only [GluePhysics.interactionLaw, h]
  cases ht : t e.opposite <;> simp [GluePhysics.bond]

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

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem west_edge (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile p i xm = westTile p ⟨i.val + 1, hi⟩ xp := by
  simp [westTile, westIncoming, westOutgoing, hi, xp, xm]

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralStateCode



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

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

theorem noLaunch_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q, g₁ ≠ .bfLaunch q)
    (h₂ : ∀ q, g₂ ≠ .bfLaunch q) :
    NoLaunch (tile2 d₁ g₁ d₂ g₂) := by
  intro e q
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_twoport (din : Direction 3) (gin : Label)
    (outPort : Option (Direction 3 × Label))
    (hin : ∀ q, gin ≠ .bfLaunch q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (fun e => if e = din then some gin else selectedPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selectedPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selectedPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

theorem noLaunch_serialTile (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfLaunch q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfLaunch q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noLaunch_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noLaunch_serialPiece (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ serialPiece xs producer incoming edge finalPort) :
    NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_serialTile xs producer incoming edge finalPort i hin hedge hfinal

theorem noLaunch_tailPiece (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ tailPiece p x) : NoLaunch a.2 := by
  exact noLaunch_serialPiece _ _ _ _ _
    (by intro q; cases q <;> simp)
    (by intro k q; cases q <;> simp)
    (by intro d g h q; cases h; cases q <;> simp)
    a ha

theorem noLaunch_lowerPiece (p : Parity) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ lowerPiece p first x) : NoLaunch a.2 := by
  exact noLaunch_serialPiece _ _ _ _ _
    (by intro q; cases q <;> simp)
    (by intro k q; cases q <;> simp)
    (by intro d g h q; cases h; cases q <;> simp)
    a ha

theorem noLaunch_westTile (p : Parity) (i : Fin 30) :
    NoLaunch (westTile p i) := by
  intro e q
  simp only [westTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_tailForkTile (p : Parity) :
    NoLaunch (tailForkTile p) := by
  intro e q
  simp only [tailForkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_middleForkTile (p : Parity) :
    NoLaunch (middleForkTile p) := by
  intro e q
  simp only [middleForkTile]
  split_ifs <;> cases q <;> simp_all

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

theorem noLaunch_westRoutePiece (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ westRoutePiece p x) : NoLaunch a.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  rw [← hi]
  exact noLaunch_westTile p i

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- An axis segment commutes with horizontal translation: its step count and
orientation depend only on coordinate differences. -/
theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    axisSegment (shiftX d a) (shiftX d b) =
      (axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [axisSegment, shiftX, hx, bne_iff_ne]
  split_ifs <;> simp [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]
  all_goals
    intro i hi horder
    omega

/-- Translating the corner list translates the entire source polyline. The
proof follows the list recursion, independently of path length. -/
theorem polyline_shiftX (d : Int) (xs : List Pt) :
    polyline (xs.map (shiftX d)) = (polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, polyline, axisSegment_shiftX,
        List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

/-- The source direction selector depends on coordinate differences, so a
common horizontal translation preserves even its fallback direction. -/
theorem toward_shiftX (d : Int) (a b : Pt) :
    toward (shiftX d a) (shiftX d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, shiftX, hp, hm]
  rfl

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners first (x + d) = (lowerCorners first x).map (shiftX d) := by
  cases first <;> simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints first (x + d) = (lowerPoints first x).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem tailPoints_shiftX (x d : Int) :
    tailPoints (x + d) = (tailPoints x).map (shiftX d) := by
  have hc : [(x + d,2,0), (x + d,2,5), (x + d + 1,2,5),
      (x + d + 1,8,5), (x + d,8,5)] =
      ([(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] : List Pt).map
        (shiftX d) := by simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  rw [hc, polyline_shiftX, List.map_dropLast]

/-- A translated path has the same row at each semantic path index. -/
theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints first x).length = (lowerPoints first 31).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

theorem tailPoints_length (x : Int) :
    (tailPoints x).length = (tailPoints 31).length := by
  have h := congrArg List.length (tailPoints_shiftX 31 (x - 31))
  simpa using h

/-- A lower-path row is independent of the release column. -/
theorem lowerTile_eq (p : Parity) (first : Bool) (x : Int)
    (i : Fin (lowerPoints first x).length) :
    serialTile (lowerPoints first x) (x,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i =
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance))
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (lowerPoints first 31) (31,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem tailTile_eq (p : Parity) (x : Int)
    (i : Fin (tailPoints x).length) :
    serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i =
    serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
      ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩ := by
  have hp := tailPoints_shiftX 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (tailPoints 31) (31,1,0)
    (.resetStart p .live) (fun k => .route p (.tailEdge k))
    (some (xm, .route p .tailFork))
    ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

theorem role_mem (p : Parity) (r : Role) :
    roleTile p r ∈ routeRoleFamily.stock :=
  Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,r)

theorem lower_serial_mem (p : Parity) (first : Bool)
    (i : Fin (lowerPoints first 31).length) :
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i ∈ routeRoleFamily.stock := by
  cases first with
  | false => simpa only [roleTile] using role_mem p (.lowerMiddle i)
  | true => simpa only [roleTile] using role_mem p (.lowerFirst i)

theorem tailPiece_mem (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ tailPiece p x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
    (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i ∈ _
  rw [tailTile_eq]
  exact role_mem p (.tail _)

theorem lowerPiece_mem (p : Parity) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ lowerPiece p first x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change serialTile (lowerPoints first x) (x,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance)) i ∈ _
  rw [lowerTile_eq]
  exact lower_serial_mem p first _

theorem westPiece_mem (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ westRoutePiece p x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  exact role_mem p (.west i)

theorem segmentPiece_mem (p : Parity) (first : Bool) (j : Nat)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ segmentPiece p first j) :
    a.2 ∈ routeRoleFamily.stock := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hprefix | hlast
  rcases List.mem_append.mp hprefix with hlower | hwest
  · exact lowerPiece_mem p first _ a hlower
  · exact westPiece_mem p _ a hwest
  · simp only [List.mem_singleton] at hlast
    subst a
    exact role_mem p .middleFork

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

theorem serialTile_edge_index (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (k : Nat) (e : Direction 3)
    (hin : incoming ≠ edge k) (hedge : Function.Injective edge)
    (hfinal : ∀ d g, finalPort = some (d,g) → g ≠ edge k)
    (hface : serialTile xs producer incoming edge finalPort i e = some (edge k)) :
    i.val = k + 1 ∨ i.val = k := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hz : i.val = 0
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      exact False.elim (hin (Option.some.inj hface))
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      have hk := hedge (Option.some.inj hface)
      left
      omega
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        exact Or.inr (hedge (Option.some.inj hface))
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        contradiction
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      cases hf : finalPort with
      | none => simp only [↓reduceIte, dite_false, dite_true, hf] at hface; contradiction
      | some dg =>
        obtain ⟨d,g⟩ := dg
        simp only [↓reduceIte, dite_false, dite_true, hf] at hface
        by_cases hd : e = d
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          exact False.elim (hfinal d g hf (Option.some.inj hface))
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          contradiction

/-- A serial row cannot receive its own outgoing edge from the opposite
direction. This uses the edge grammar and direction involution only. -/
theorem serialTile_no_own_edge (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length) (hin : incoming ≠ edge i.val)
    (hedge : Function.Injective edge) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite ≠
      some (edge i.val) := by
  intro hface
  let d := toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
  by_cases he : d.opposite = toward (point xs i) (prior xs producer i)
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      apply hin
      simpa only [hz] using Option.some.inj hface
    · simp only [hz, ↓reduceIte] at hface
      have h := hedge (Option.some.inj hface)
      omega
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, hn, ↓reduceIte] at hface
    have hd : d.opposite ≠ d := Direction.opposite_ne_self d
    change (if d.opposite = d then some (edge i.val) else none) = _ at hface
    simp only [hd, ↓reduceIte] at hface
    contradiction

theorem serial_next_receiver (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length)
    (hreverse : toward (point xs ⟨i.val + 1,hn⟩) (point xs i) =
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite) :
    serialTile xs producer incoming edge finalPort ⟨i.val + 1,hn⟩
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite =
        some (edge i.val) := by
  have hz : i.val + 1 ≠ 0 := by omega
  simp only [serialTile, prior, hz, ↓reduceIte, Nat.add_sub_cancel]
  rw [hreverse]
  simp

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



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

-- source: Tile.Construction.Passes.Fan.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoLaunch (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noLaunch_tile2
  · intro q; simp
  · intro q; simp

theorem noLaunch_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

end Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (westIncoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [westIncoming, incomingCode, hi]
  · simp [westIncoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective westIncoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

theorem west_fibre_xp (p : Parity) (i : Fin 30) :
    westFamily.fibre xp (some (.west p (westIncoming i))) =
      {westTile p i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨⟨q,j⟩, hj⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change westTile q j = t at hj
    rw [← hj] at hface ⊢
    have hlabel : Label.west q (westIncoming j) = .west p (westIncoming i) := by
      simpa [westTile] using hface
    have hp : q = p := (Label.west.inj hlabel).1
    have hi : j = i := incoming_injective (Label.west.inj hlabel).2
    subst q; subst j
    simp
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock westFamily (p,i), by simp [westTile]⟩

end Tile.Construction.Passes.Fan.StructuralWestReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noWest_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .west q w) (h₂ : ∀ q w, g₂ ≠ .west q w) :
    NoWest (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noWest_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoWest (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noWest_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoWest (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noWest_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoWest (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noWest_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoWest x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noWest_readerTile p s b r

theorem noWest_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_guideTile p s i

theorem noWest_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_excursionTile p s b i

theorem noWest_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoWest (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noWest_tile2
  · intro q w; simp
  · intro q w; simp

theorem noWest_startTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startTile p s b) := by
  cases p <;> exact noWest_north_tile2 _ _ _ _

theorem noWest_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startSecondTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoWest (bridgeStartTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoWest (northCornerTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoWest (northRunTile p s b i) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoWest x.2 := by
  cases p
  · simp [rawStorePiece, noWest_startTile, noWest_bridgeStartTile,
      noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile false s b i
    · exact noWest_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noWest_startTile, noWest_startSecondTile,
      noWest_bridgeStartTile, noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile true s b i
    · exact noWest_oddTerminal true s b (a, t) h

theorem noWest_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noWest_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noWest_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoWest t := noWest_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_north_tile2 _ _ _ _
    · simpa only [hbridge] using noWest_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noWest_changedStoreTile p s b q t ht

theorem noWest_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noWest_returnTile p s b i e q w

theorem noWest_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noWest_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noWest_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noWest_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_changedReturnTile p s b i
    · exact noWest_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noWest_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noWest_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noWest_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoWest t := by
      cases p
      · exact noWest_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noWest_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noWest_changedLoTile p s b q t ht

theorem noWest_forkTile (p : Parity) (s : State) (b : Bool) :
    NoWest (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noWest_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoWest x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noWest_readerPiece p s b x hreader
  · exact noWest_nativeStorePiece p s b x hstore
  · exact noWest_excursionPiece p s b x hexcursion
  · exact noWest_nativeReturnPiece p s b x hreturn

theorem noWest_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoWest x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noWest_nativeStationPiece p s b x hnative
  · exact noWest_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noWest_forkTile p s b

theorem stationFamily_noWest (e : Direction 3) (q : Parity) (w : WestPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.west q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noWest_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

end Tile.Construction.Passes.Fan.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchStation

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

end Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralInventory

end Tile.Construction.Passes.Fan.StructuralCanonicalInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem incoming_ne_arrive (i : Fin 30) : westIncoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (westIncoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west (q p : Parity) (i : Fin 30) (r : Role)
    (hface : roleTile q r xp = some (.west p (westIncoming i))) :
    ∃ j : Fin 30, r = .west j := by
  cases r with
  | west j => exact ⟨j,rfl⟩
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p (westIncoming i))
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork =>
    have hbad := incoming_ne_arrive i
    simp [roleTile, middleForkTile, xp, xm, zm, zp] at hface
    exact False.elim (hbad hface.2.symm)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p (westIncoming i)) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

/-- The final west edge enters the actual middle fork; no other route role
receives its arrival port on the east face. -/
theorem role_receiver_arrive (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.west p .arrive)) :
    r = .middleFork := by
  cases r with
  | west j =>
    have hb := incoming_ne_arrive j
    have hh : westIncoming j = .arrive := by
      have hh' : Label.west q (westIncoming j) = .west p .arrive := by
        simpa [roleTile,westTile] using hface
      exact (Label.west.inj hh').2
    exact False.elim (hb hh)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p .arrive)
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork => rfl
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p .arrive) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

theorem routeRoleFamily_west_fibre (p : Parity) (i : Fin 30) :
    routeRoleFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨j,rfl⟩ := role_receiver_west q p i r hface
    have hm : westTile q j ∈ westFamily.fibre xp (some (.west p (westIncoming i))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨Tile.Construction.Family.Family.gen_mem_stock
          westFamily (q,j),hface⟩
    rw [west_fibre_xp] at hm
    exact hm
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,.west i), by
        simp [westTile]⟩

/-- Native station and BF launcher faces do not receive west ports. -/
theorem canonical_west_port_fibre (p : Parity) (w : WestPort) :
    canonicalFanFamily.fibre xp (some (.west p w)) = routeRoleFamily.fibre xp
        (some (.west p w)) := by
  have hs : Tile.Construction.Passes.Fan.Station.stationFamily.fibre xp
      (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    rintro ht
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp p w t ht hface
  have hb : bfLauncherFamily.fibre xp (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    simp [bfLauncherFamily, bfLauncherTile, xp, zm] at hface
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb]
  simp

theorem canonical_west_fibre (p : Parity) (i : Fin 30) :
    canonicalFanFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  rw [canonical_west_port_fibre,routeRoleFamily_west_fibre]

/-- The final west tile hands off to the source middle fork in the joint
stock. The fork's later two-way release is handled separately. -/
theorem canonical_arrive_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.west p .arrive)) = {middleForkTile p} := by
  rw [canonical_west_port_fibre]
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    have hrole := role_receiver_arrive q p r hface
    subst r
    have hpar : q = p := by
      simpa [roleTile,middleForkTile] using hface
    subst q
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,.middleFork),
      by simp [roleTile,middleForkTile]⟩

/-- Receiver law used by the pass frontier, in a system programmed with the
same joint-local generator. Full-U4 transport is a separate fibre equality. -/
theorem mem_west_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p i) xm ↔ t = westTile p ⟨i.val + 1,hi⟩ := by
  let j : Fin 30 := ⟨i.val + 1,hi⟩
  have hu : westTile p i xm = some (.west p (westIncoming j)) := by
    rw [west_edge p i hi]
    simp [westTile,j]
  have hf := canonical_west_fibre p j
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p (westIncoming j)))) ↔ t = westTile p j
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p (westIncoming j)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p (westIncoming j),hface,rfl,hpos _⟩

/-- The final west phase enters the actual middle-fork role. -/
theorem mem_arrive_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p 29) xm ↔ t = middleForkTile p := by
  have hu : westTile p 29 xm = some (.west p .arrive) := by
    simp [westTile,westOutgoing,xm,xp]
  have hf := canonical_arrive_fibre p
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .arrive))) ↔ t = middleForkTile p
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .arrive) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .arrive,hface,rfl,hpos _⟩

/-- The source west corridor has distinct cells, independently of its
station's horizontal translation. -/
theorem west_position_injective (x : Int) :
    Function.Injective (fun i : Fin 30 => pos (x - 2 - (i.val : Int)) 8 5) := by
  intro i j h
  have hx := congrFun h 0
  simp only [pos, Matrix.cons_val_zero] at hx
  apply Fin.ext
  omega

/-- Consecutive source roles occupy adjacent cells in the west direction. -/
theorem west_position_next (x : Int) (i : Fin 30) (hi : i.val + 1 < 30) :
    nbr (pos (x - 2 - (i.val : Int)) 8 5) xm =
      pos (x - 2 - ((i.val + 1 : Nat) : Int)) 8 5 := by
  funext a
  fin_cases a <;>
    simp [nbr,Position.translate,Direction.step,AxisSign.coefficient,xm,pos] <;>
    omega

/-- An interior west step needs only a vacant successor and its occupied
predecessor. Its receiver is derived from the joint semantic stock, and the
remaining four faces are blank. This supplies the local route obligation
without a generated port-index certificate. -/
theorem west_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q xm ∉ occupied) (hprev : nbr q xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,westTile p i),xm,(nbr q xm,westTile p ⟨i.val + 1,hi⟩)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_west_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro e he
    by_cases hp : e = xp
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [westTile,hp,he])

end Tile.Construction.Passes.Fan.StructuralWestJoint

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.ATAM

end Tile.Construction.Passes.Fan.StructuralGuideJoint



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

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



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

section Peel

end Peel

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj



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

-- source: Tile.Construction.Passes.Fan.ReleaseExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noRoute_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .route q w) (h₂ : ∀ q w, g₂ ≠ .route q w) :
    NoRoute (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoRoute (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noRoute_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoRoute (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noRoute_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoRoute (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noRoute_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoRoute x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noRoute_readerTile p s b r

theorem noRoute_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_guideTile p s i

theorem noRoute_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_excursionTile p s b i

theorem noRoute_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoRoute (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noRoute_tile2
  · intro q w; simp
  · intro q w; simp

theorem noRoute_startTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startTile p s b) := by
  cases p <;> exact noRoute_north_tile2 _ _ _ _

theorem noRoute_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startSecondTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (bridgeStartTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (northCornerTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoRoute (northRunTile p s b i) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoRoute x.2 := by
  cases p
  · simp [rawStorePiece, noRoute_startTile, noRoute_bridgeStartTile,
      noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile false s b i
    · exact noRoute_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noRoute_startTile, noRoute_startSecondTile,
      noRoute_bridgeStartTile, noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile true s b i
    · exact noRoute_oddTerminal true s b (a, t) h

theorem noRoute_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noRoute_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noRoute_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoRoute t := noRoute_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_north_tile2 _ _ _ _
    · simpa only [hbridge] using noRoute_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noRoute_changedStoreTile p s b q t ht

theorem noRoute_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noRoute_returnTile p s b i e q w

theorem noRoute_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noRoute_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noRoute_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noRoute_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_changedReturnTile p s b i
    · exact noRoute_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noRoute_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noRoute_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noRoute_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoRoute t := by
      cases p
      · exact noRoute_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noRoute_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noRoute_changedLoTile p s b q t ht

theorem noRoute_forkTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoRoute x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noRoute_readerPiece p s b x hreader
  · exact noRoute_nativeStorePiece p s b x hstore
  · exact noRoute_excursionPiece p s b x hexcursion
  · exact noRoute_nativeReturnPiece p s b x hreturn

theorem noRoute_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoRoute x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noRoute_nativeStationPiece p s b x hnative
  · exact noRoute_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noRoute_forkTile p s b

theorem stationFamily_noRoute (e : Direction 3) (q : Parity) (w : RoutePort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.route q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noRoute_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

end Tile.Construction.Passes.Fan.ReleaseExclusion



end

-- source: Tile.Construction.Passes.Fan.ReleaseTailPrefix
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

theorem tailEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.tailEdge k)) := by
  intro a b h
  exact RoutePort.tailEdge.inj ((Label.route.inj h).2)

/-- The source tail's finite geometry has reverse incoming faces at every
edge, including the corners. -/
theorem tail_reverse (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    toward (point (tailPoints 31) (tailNext i hi)) (point (tailPoints 31) i) =
      (tailDirection i hi).opposite := by
  revert i hi
  decide

/-- A route role carrying a private tail edge on its receiver face is the
successor tail role; the current row cannot receive its own outgoing edge. -/
theorem routeRole_tailEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (hface : roleTile q r (tailDirection i hi).opposite =
      some (.route p (.tailEdge i.val))) :
    q = p ∧ r = .tail (tailNext i hi) := by
  cases r with
  | tail j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) j i.val (tailDirection i hi).opposite
        (by simp) (tailEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, by exact congrArg Role.tail (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
          (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i
          (tailDirection i hi).opposite = _ at hface
        exact False.elim (serialTile_no_own_edge (tailPoints 31) (31,1,0)
          (.resetStart p .live) (fun k => .route p (.tailEdge k))
          (some (xm, .route p .tailFork)) i hi (by simp)
          (tailEdge_injective p) hface)
    · have h := serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart q .live) (fun k => .route q (.tailEdge k))
        (some (xm, .route q .tailFork)) j (.route p (.tailEdge i.val))
        (by simp) (by intro k; simp [hqp])
        (by intro d g hf; cases hf; simp) (tailDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.tailEdge i.val)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) (tailDirection i hi).opposite
    by_cases hd : (tailDirection i hi).opposite = zp
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      split at hface <;> simp_all
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile, westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile, gateTile] at hface; split_ifs at hface <;> simp_all

/-- The receiver fibre of each private tail edge is a singleton in the
complete canonical stock; station and BF launchers have no route labels. -/
theorem canonical_tailEdge_fibre (p : Parity)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    canonicalFanFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
  have hr : routeRoleFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hr
      rw [← hr] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      refine ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily
          (p,.tail (tailNext i hi)), ?_⟩
      change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
        (tailNext i hi) (tailDirection i hi).opposite = _
      exact serial_next_receiver (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) i hi (tail_reverse i hi)
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.tailEdge i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (tailDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

/-- The producer's private edge points to the next source cell. -/
theorem tail_neighbor (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    nbr (tailPosition i) (tailDirection i hi) = tailPosition (tailNext i hi) := by
  revert i hi
  decide

/-- The next source cell is absent from the occupied prefix. -/
theorem tail_next_vacant (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ∉ tailOccupied i := by
  revert i hi
  decide

/-- The current row exposes precisely its next private edge on the source
forward face. -/
theorem tail_outgoing (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    roleTile p (.tail i) (tailDirection i hi) =
      some (.route p (.tailEdge i.val)) := by
  cases p
  all_goals revert i hi; decide

/-- Every nonforward face is either blank or faces an already occupied
source prefix cell (the reset parent at index zero). -/
theorem tail_other_guard (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) (d : Direction 3)
    (hd : d ≠ tailDirection i hi) :
    nbr (tailPosition i) d ∈ tailOccupied i ∨ roleTile p (.tail i) d = none := by
  cases p
  all_goals revert i hi d hd; decide

/-- Physical incoming membership transports the canonical singleton fibre
through the actual glue and stock equations. -/
theorem mem_tail_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail i)) (tailDirection i hi) ↔
      t = roleTile p (.tail (tailNext i hi)) := by
  rw [mem_incomingTiles, tail_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (tailDirection i hi).opposite)
    (some (.route p (.tailEdge i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (tailDirection i hi).opposite =
        some (.route p (.tailEdge i.val)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) := by
      rw [canonical_tailEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.tailEdge i.val),hface,rfl,hpos _⟩

/-- Every pre-fork source tail edge satisfies the indexed singleton-step
contract with the exact carried reset-parent blocker. -/
theorem tail_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupied i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tail_neighbor i hi
  · exact tail_next_vacant i hi
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tail_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases tail_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem tailOccupied_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupied (tailNext i hi) = insert (tailPosition i) (tailOccupied i) := by
  revert i hi
  decide

theorem tailMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (tailPoints 31).length) :
    tailMoveNat p k = tailMove p ⟨k,hk⟩ := by
  simp [tailMoveNat, hk]

/-- The source tail list is the bounded role sequence used above. -/
theorem tailPiece_eq_moves (p : Parity) :
    tailPiece p 31 =
      ((List.range' 0 (tailPoints 31).length).map (tailMoveNat p)) := by
  cases p <;> rfl

end Tile.Construction.Passes.Fan.ReleaseTailPrefix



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

-- source: Tile.Construction.Passes.Fan.ReleaseForkBranch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Both branches are exposed by the source's physical fork tile. -/
theorem fork_lower_face (p : Parity) :
    tailForkTile p zm = some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The lower route begins one cell beneath the fork. -/
theorem lowerFirst_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) zp =
      some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The reusable head role can also receive immediately above the fork.
Its source placement is later translated, but its physical six-face tile is
already present in the canonical local stock. -/
theorem headFirst_receiver (p : Parity) :
    roleTile p (.head headFirstIndex) zm =
      some (.route p .upperStart) := by
  cases p <;> decide

end Tile.Construction.Passes.Fan.ReleaseForkBranch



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

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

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

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Fan.ReleaseGuideBlocker
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseGuideBlocker

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Driver

/-- This is the actual guide cell immediately above the first release fork. -/
theorem guideBlocker_point : thisPoint guideBlockerIndex = (31,8,6) := by
  decide

theorem guideBlocker_mem_station (p : Parity) (s : State) (b : Bool) :
    (pos 31 8 6,guideTile p (nextState s b) guideBlockerIndex) ∈
      stationPiece p s b := by
  have hg : (pos 31 8 6,guideTile p (nextState s b) guideBlockerIndex) ∈
      guidePiece p (nextState s b) := by
    unfold guidePiece
    apply List.mem_map.mpr
    refine ⟨guideBlockerIndex,by simp,?_⟩
    simp only [guideBlocker_point]
  simp only [stationPiece,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inr hg)

end Tile.Construction.Passes.Fan.ReleaseGuideBlocker



end

-- source: Tile.Construction.Passes.Fan.ReleaseForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

theorem lowerFirst_later_ne_start (p : Parity)
    (j : Fin (lowerPoints true 31).length) (hj : j.val ≠ 0) :
    roleTile p (.lowerFirst j) zp ≠
      some (.route p (.lowerStart true)) := by
  intro hface
  simp only [roleTile,serialTile] at hface
  split_ifs at hface <;> simp_all

/-- In the route role grammar, only the first lower row receives the
tail-fork's selected lowerStart port on `zp`. -/
theorem routeRole_lowerStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zp = some (.route p (.lowerStart true))) :
    q = p ∧ r = .lowerFirst lowerFirstIndex := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = lowerFirstIndex := Fin.ext hj
        exact ⟨rfl, congrArg Role.lowerFirst he⟩
      · exact False.elim (lowerFirst_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
        (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf; simp) zp
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.lowerStart true)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) zp
    simp only [roleTile,headTile,if_pos rfl] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => exact False.elim (h (by simpa only [hb] using hface))
    | some bay => simp only [hb] at hface; cases hface
  | tailFork => simp [roleTile,tailForkTile,zp,xp,zm] at hface
  | middleFork => simp [roleTile,middleForkTile,zp,xp,zm] at hface
  | west j => simp [roleTile,westTile,zp,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zp,zm] at hface

/-- The selected lower port has exactly one physical receiver in the
canonical FAN-local stock. -/
theorem canonical_lowerStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
  have hr : routeRoleFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
        (.lowerFirst lowerFirstIndex),lowerFirst_receiver p⟩
  have hs : stationFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zp p (.lowerStart true) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zp = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

/-- The selected lower receiver relation remains a singleton after actual
glue-strength and stock transport. -/
theorem mem_fork_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (tailForkTile p) zm ↔
      t = roleTile p (.lowerFirst lowerFirstIndex) := by
  rw [mem_incomingTiles,fork_lower_face]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.lowerStart true)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t zp = some (.route p (.lowerStart true)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) := by
      rw [canonical_lowerStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerStart true),hface,rfl,hpos _⟩

theorem fork_lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) forkOccupied
      ⟨(pos 31 8 5,tailForkTile p),zm,
        (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · change pos 31 8 4 ∉ forkOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_fork_lower_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos 31 8 5) xp ∈ forkOccupied
      decide
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 5) zp ∈ forkOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hxp (by decide))
      | exact False.elim (hzp (by decide))
      | (cases p <;> decide)

end Tile.Construction.Passes.Fan.ReleaseForkJoint



end

-- source: Tile.Construction.Passes.Fan.ReleaseTailFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseForkJoint

/-- A route role receiving tailFork on the east face is the physical fork
role itself; the final tail row exposes that port only on its west face. -/
theorem routeRole_tailFork_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.route p .tailFork)) :
    q = p ∧ r = .tailFork := by
  cases r with
  | tail j =>
    have h := serialTile_ne_face (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .tailFork) xp
      (by simp) (by intro k; simp)
      (by intro d g hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p .tailFork) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) xp
    simp only [roleTile,headTile,show xp ≠ zp by decide,↓reduceIte] at hface
    exact False.elim (h hface)
  | tailFork =>
    have hp : q = p := by
      simpa [roleTile,tailForkTile,xp] using hface
    exact ⟨hp,rfl⟩
  | middleFork => simp [roleTile,middleForkTile,xp] at hface
  | west j => simp [roleTile,westTile,xp] at hface
  | gate bay => simp [roleTile,gateTile,xp,zp,zm] at hface

theorem canonical_tailFork_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
  have hr : routeRoleFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailFork_receiver q p r hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p .tailFork,
        by cases p <;> decide⟩
  have hs : stationFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute xp p .tailFork t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q xp = _ at hface
    simpa [bfLauncherTile,xp,zm] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_tailFork_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail tailLastIndex)) xm ↔
      t = tailForkTile p := by
  have hout : roleTile p (.tail tailLastIndex) xm = some (.route p .tailFork) := by
    cases p <;> decide
  rw [mem_incomingTiles,hout]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.route p .tailFork))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.route p .tailFork) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailFork_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) := by
      rw [canonical_tailFork_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .tailFork,hface,rfl,hpos _⟩

/-- The final serial tail edge has a unique fork receiver, with its earlier
tail predecessor occupied. The upper guide blocker is carried for the next
step but is not needed to guard the last tail row. -/
theorem tailLast_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) tailLastOccupied
      ⟨(tailPosition tailLastIndex,roleTile p (.tail tailLastIndex)),xm,
        (pos 31 8 5,tailForkTile p)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (tailPosition tailLastIndex) xm = pos 31 8 5
    decide
  · change pos 31 8 5 ∉ tailLastOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tailFork_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hprev : d = ym
    · subst d
      left
      change nbr (tailPosition tailLastIndex) ym ∈ tailLastOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ xm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hprev (by decide))
      | (cases p <;> decide)

/-- The occupied set after the last tail row is exactly the fork joint's
carried set: the reset parent, earlier tail, final tail, and guide blocker. -/
theorem forkOccupied_eq_tailLast :
    forkOccupied = insert (tailPosition tailLastIndex) tailLastOccupied := by
  simp only [forkOccupied,tailLastOccupied,Finset.insert_comm]

/-- The two physical handoffs at the tail fork use the same carried blocker. -/
theorem tailLast_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) tailLastOccupied
      [tailMove p tailLastIndex,
       (pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))] := by
  change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
    tailLastOccupied
    ⟨tailMove p tailLastIndex,out,(pos 31 8 5,tailForkTile p)⟩) ∧
    RouteOK S (canonicalIndex S.tileSet)
      (insert (tailPosition tailLastIndex) tailLastOccupied)
      [(pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]
  constructor
  · exact ⟨xm,tailLast_fork_localStep S hstock hpos p⟩
  · rw [← forkOccupied_eq_tailLast]
    exact ⟨⟨zm,fork_lower_localStep S hstock hpos p⟩,trivial⟩

theorem tail_next_ne_guide (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ≠ pos 31 8 6 := by
  revert i hi
  decide

theorem tail_localStep_withGuide (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  obtain ⟨hn,hvac,hfiber,hguard⟩ := tail_localStep S hstock hpos p i hi
  refine ⟨hn,?_,hfiber,?_⟩
  · simp only [tailOccupiedWithGuide,Finset.mem_insert,not_or]
    exact ⟨tail_next_ne_guide i hi,hvac⟩
  · intro d hd
    rcases hguard d hd with hocc | hblank
    · exact Or.inl (Finset.mem_insert_of_mem hocc)
    · exact Or.inr hblank

theorem tailOccupiedWithGuide_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupiedWithGuide (tailNext i hi) =
      insert (tailPosition i) (tailOccupiedWithGuide i) := by
  simp only [tailOccupiedWithGuide,tailOccupied_succ i hi,Finset.insert_comm]

/-- The bounded source tail continues through the physical fork and the
selected lower attachment, carrying the already occupied station guide cell. -/
theorem tail_range_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (tailPoints 31).length)
    (hend : k + n = (tailPoints 31).length) :
    RouteOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide ⟨k,hk⟩)
      (((List.range' k n).map (tailMoveNat p)) ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hlast : k = tailLastIndex.val := by
        simp only [tailLastIndex] at *
        omega
      subst k
      have hfin : (⟨tailLastIndex.val,hk⟩ : Fin (tailPoints 31).length) =
          tailLastIndex := Fin.ext rfl
      simpa only [List.range'_succ,List.range'_zero,List.map_cons,
        List.map_nil,List.nil_append,tailMoveNat_eq p tailLastIndex.val hk,
        hfin,tailOccupiedWithGuide,tailLastOccupied,List.cons_append] using
        tailLast_fork_lower_route S hstock hpos p
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (tailOccupiedWithGuide ⟨k,hk⟩)
        ⟨tailMoveNat p k,out,tailMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        refine ⟨tailDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [tailMoveNat_eq p k hk,tailMoveNat_eq p (k+1) hk1,
          tailNext] using tail_localStep_withGuide S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        have h := ih (k+1) hk1 (by omega)
        rw [tailMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (tailPosition ⟨k,hk⟩) (tailOccupiedWithGuide ⟨k,hk⟩)) _
        rw [← tailOccupiedWithGuide_succ ⟨k,hk⟩ hk1]
        change RouteOK S (canonicalIndex S.tileSet)
          (tailOccupiedWithGuide ⟨k+1,hk1⟩)
          (((List.range' (k+1) (n+1)).map (tailMoveNat p)) ++
            [(pos 31 8 5,tailForkTile p),
             (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))])
        exact h

theorem tailPiece_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 8 6,pos 31 1 0}
      (tailPiece p 31 ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  have h := tail_range_fork_lower_route S hstock hpos p
    (tailPoints 31).length 0 (by decide) (by omega)
  simpa only [tailPiece_eq_moves,tailOccupiedWithGuide,tailOccupied,
    List.take_zero,List.map_nil,List.toFinset_nil,Finset.insert_empty,
    ] using h

end Tile.Construction.Passes.Fan.ReleaseTailFork



end

-- source: Tile.Construction.Passes.Fan.HeadPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Prefix.PolylineAdjacency

theorem axisSegment_eq (a b : Pt) :
    axisSegment a b = Tile.Construction.Prefix.Guide.axisSegment a b := rfl

theorem toward_eq (a b : Pt) :
    toward a b = Tile.Construction.Prefix.NativeReturn.toward a b := rfl

theorem polyline_eq (xs : List Pt) :
    polyline xs = Tile.Construction.Prefix.Guide.polyline xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [polyline, Tile.Construction.Prefix.Guide.polyline,
        axisSegment_eq, ih]

theorem q6_polyline_flatMap (xs : List Pt) :
    Tile.Construction.Prefix.Guide.polyline xs =
      match xs with
      | [] => []
      | a :: _ => a :: (xs.zip xs.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [Tile.Construction.Prefix.Guide.polyline, ih]
      simp

end Tile.Construction.Passes.Fan.HeadPolyline



end

-- source: Tile.Construction.Passes.Fan.HeadSegments
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Prefix.PolylineAdjacency

theorem ptPos_injective :
    Function.Injective (fun q : Pt => pos q.1 q.2.1 q.2.2) := by
  intro a b h
  apply Prod.ext
  · have hx := congrFun h 0
    simpa [pos] using hx
  · apply Prod.ext
    · have hy := congrFun h 1
      simpa [pos] using hy
    · have hz := congrFun h 2
      simpa [pos] using hz

end Tile.Construction.Passes.Fan.HeadSegments



end

-- source: Tile.Construction.Passes.Fan.LowerPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadSegments (ptPos_injective)

open Tile.Construction.Prefix.PolylineAdjacency

theorem lower_goodSegments : GoodSegments lowerSegments := by decide +kernel

theorem lower_flatMap_head :
    (lowerSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem lower_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem lowerPoints_eq_segments :
    lowerPoints true 31 = [((31,8,4) : Pt)] ++
      lowerSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners true 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem lower_chain : Chain (lowerPoints true 31) := by
  let ys := lowerSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ lower_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from lower_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact lower_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [lowerPoints_eq_segments] using hc

theorem lower_segment_nodup :
    ∀ ab ∈ lowerSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem lower_segment_pairwise :
    lowerSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : lowerSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem lower_first_fresh :
    ∀ ab ∈ lowerSegments,
      ((31,8,4) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem lowerPoints_nodup : (lowerPoints true 31).Nodup := by
  rw [lowerPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ lowerSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (lowerSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (lower_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨lower_segment_nodup, lower_segment_pairwise⟩⟩)

theorem lower_point_x_ge (q : Pt) (hq : q ∈ lowerPoints true 31) :
    30 ≤ q.1 := by
  rw [lowerPoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ lowerSegments, ∀ q ∈
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem lowerPosition_injective
    (i j : Fin (lowerPoints true 31).length)
    (h : lowerPosition i = lowerPosition j) : i = j := by
  have hp : point (lowerPoints true 31) i = point (lowerPoints true 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff lowerPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem lower_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints true 31 := by
  rw [lowerPoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ lowerSegments,
        ((31,8,5) : Pt) ∉
          Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem lower_reverse (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    toward (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) = (lowerDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))).opposite at hrev
  simpa only [lowerDirection, toward_eq] using hrev

theorem lower_neighbor (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    nbr (lowerPosition i) (lowerDirection i hi) =
      lowerPosition (lowerNext i hi) := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (lowerPosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))) =
    lowerPosition (lowerNext i hi) at hg
  simpa only [lowerDirection, toward_eq] using hg

theorem lower_next_vacant (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerPosition (lowerNext i hi) ∉ lowerOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [lowerPosition] using hparent)
    exact lower_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints true 31).length := by omega
    have hpos : lowerPosition ⟨j,hjb⟩ = lowerPosition (lowerNext i hi) := by
      simpa only [lowerPositionNat, dif_pos hjb] using he
    have hidx := lowerPosition_injective ⟨j,hjb⟩ (lowerNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [lowerNext, Fin.val_mk] at hv
    omega

theorem lower_prior_neighbor (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) = lowerPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints true 31).length := by
      dsimp [j]
      omega
    have hnext : lowerNext j hj = i := Fin.ext (by dsimp [lowerNext,j]; omega)
    have hprior : prior (lowerPoints true 31) (31,8,5) i =
        point (lowerPoints true 31) j := by
      simp [prior,hz,j]
    have hrev := lower_reverse j hj
    rw [hnext] at hrev
    have hstep := lower_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (lowerPosition j) (lowerDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [lowerPriorPosition,hz,j] using hback

theorem lower_prior_occupied (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) ∈ lowerOccupied i := by
  rw [lower_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [lowerPriorPosition,hz,lowerOccupied]
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : lowerPosition j ∈
        (Finset.range i.val).image lowerPositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [lowerPositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [lowerPriorPosition,hz,j] using hmem)

theorem lower_forward_ne_prior (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerDirection i hi ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
  intro he
  have hnext := lower_neighbor i hi
  have hprev := lower_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : lowerPosition (lowerNext i hi) = pos 31 8 5 := by
      simpa [lowerPriorPosition,hz] using hprev
    exact lower_parent_fresh (by
      have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [lowerPosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have heq : lowerPosition (lowerNext i hi) = lowerPosition j := by
      simpa [lowerPriorPosition,hz,j] using hprev
    have hidx := lowerPosition_injective (lowerNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [lowerNext,j] at hv
    omega

end Tile.Construction.Passes.Fan.LowerPolyline



end

-- source: Tile.Construction.Passes.Fan.MiddlePolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadSegments (ptPos_injective)

open Tile.Construction.Prefix.PolylineAdjacency

theorem middle_goodSegments : GoodSegments middleSegments := by decide +kernel

theorem middle_flatMap_head :
    (middleSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem middle_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem middlePoints_eq_segments :
    lowerPoints false 31 = [((31,8,4) : Pt)] ++
      middleSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners false 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem middle_chain : Chain (lowerPoints false 31) := by
  let ys := middleSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ middle_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from middle_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact middle_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [middlePoints_eq_segments] using hc

theorem middle_segment_nodup :
    ∀ ab ∈ middleSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem middle_segment_pairwise :
    middleSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : middleSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem middle_first_fresh :
    ∀ ab ∈ middleSegments,
      ((31,8,4) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem middlePoints_nodup : (lowerPoints false 31).Nodup := by
  rw [middlePoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ middleSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (middleSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (middle_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨middle_segment_nodup, middle_segment_pairwise⟩⟩)

theorem middle_point_x_ge (q : Pt) (hq : q ∈ lowerPoints false 31) :
    30 ≤ q.1 := by
  rw [middlePoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ middleSegments, ∀ q ∈
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem middlePosition_injective
    (i j : Fin (lowerPoints false 31).length)
    (h : middlePosition i = middlePosition j) : i = j := by
  have hp : point (lowerPoints false 31) i = point (lowerPoints false 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff middlePoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem middle_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints false 31 := by
  rw [middlePoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ middleSegments,
        ((31,8,5) : Pt) ∉
          Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem middle_reverse (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    toward (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) = (middleDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))).opposite at hrev
  simpa only [middleDirection, toward_eq] using hrev

theorem middle_neighbor (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    nbr (middlePosition i) (middleDirection i hi) =
      middlePosition (middleNext i hi) := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (middlePosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))) =
    middlePosition (middleNext i hi) at hg
  simpa only [middleDirection, toward_eq] using hg

theorem middle_next_vacant (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middlePosition (middleNext i hi) ∉ middleOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [middlePosition] using hparent)
    exact middle_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints false 31).length := by omega
    have hpos : middlePosition ⟨j,hjb⟩ = middlePosition (middleNext i hi) := by
      simpa only [middlePositionNat, dif_pos hjb] using he
    have hidx := middlePosition_injective ⟨j,hjb⟩ (middleNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [middleNext, Fin.val_mk] at hv
    omega

theorem middle_prior_neighbor (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) = middlePriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints false 31).length := by
      dsimp [j]
      omega
    have hnext : middleNext j hj = i := Fin.ext (by dsimp [middleNext,j]; omega)
    have hprior : prior (lowerPoints false 31) (31,8,5) i =
        point (lowerPoints false 31) j := by
      simp [prior,hz,j]
    have hrev := middle_reverse j hj
    rw [hnext] at hrev
    have hstep := middle_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (middlePosition j) (middleDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [middlePriorPosition,hz,j] using hback

theorem middle_prior_occupied (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) ∈ middleOccupied i := by
  rw [middle_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [middlePriorPosition,hz,middleOccupied]
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : middlePosition j ∈
        (Finset.range i.val).image middlePositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [middlePositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [middlePriorPosition,hz,j] using hmem)

theorem middle_forward_ne_prior (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleDirection i hi ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
  intro he
  have hnext := middle_neighbor i hi
  have hprev := middle_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : middlePosition (middleNext i hi) = pos 31 8 5 := by
      simpa [middlePriorPosition,hz] using hprev
    exact middle_parent_fresh (by
      have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [middlePosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have heq : middlePosition (middleNext i hi) = middlePosition j := by
      simpa [middlePriorPosition,hz,j] using hprev
    have hidx := middlePosition_injective (middleNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [middleNext,j] at hv
    omega

end Tile.Construction.Passes.Fan.MiddlePolyline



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

-- source: Tile.Construction.Passes.Fan.ReleaseLowerHandoff
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseLowerHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Driver

theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

theorem lowerSecond_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerIndex1) ym =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

theorem lower_role_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r ym = some (.route p (.lowerEdge true 0))) :
    q = p ∧ r = .lowerFirst lowerIndex1 := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance)) j 0 ym
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = lowerIndex0 := Fin.ext hself
        subst j
        have hbad : roleTile p (.lowerFirst lowerIndex0) ym =
            (some (.route p (.lowerEdge true 0))) := hface
        have hno : roleTile p (.lowerFirst lowerIndex0) ym ≠
            (some (.route p (.lowerEdge true 0))) := by
          cases p <;> decide +kernel
        exact False.elim (hno hbad)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
        (by simp) (by intro n; simp [hqp])
        (by intro d g hf; cases hf; simp) ym
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none j
      (.route p (.lowerEdge true 0)) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) ym
    simpa [roleTile,headTile,ym,zp] using h hface
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

theorem lowerEdge0_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
  have hr : routeRoleFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := lower_role_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerFirst lowerIndex1),
        lowerSecond_receiver p⟩
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute ym p (.lowerEdge true 0) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q ym = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

theorem lowerFirst_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerIndex0) yp =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

theorem lowerFirst_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerIndex0)) yp ↔
      t = roleTile p (.lowerFirst lowerIndex1) := by
  rw [mem_incomingTiles,lowerFirst_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t ym)
    (some (.route p (.lowerEdge true 0)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t ym = some (.route p (.lowerEdge true 0)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [lowerEdge0_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) := by
      rw [lowerEdge0_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true 0),hface,rfl,hpos _⟩

/-- The first lower source tile has exactly the second lower tile as its new
forward receiver; its return face points to the already placed release fork. -/
theorem lowerFirst_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) lowerStartOccupied
      ⟨(pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),yp,lowerSecond p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 4) yp = pos 31 9 4
    decide +kernel
  · change pos 31 9 4 ∉ lowerStartOccupied
    decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerFirst_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ lowerStartOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ yp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hzp (by decide +kernel))
      | (cases p <;> decide +kernel)

end Tile.Construction.Passes.Fan.ReleaseLowerHandoff



end

-- source: Tile.Construction.Passes.Fan.LowerFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.LowerPolyline

theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

/-- A lower private edge cannot be a head gate override. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.lowerEdge true k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.lowerEdge true k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- The serial lower route reverses every next-row edge. -/
theorem lower_receiver (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    roleTile p (.lowerFirst (lowerNext i hi)) (lowerDirection i hi).opposite =
      some (.route p (.lowerEdge true i.val)) :=
  -- The role tile is the serial tile by definition; the term is checked against the
  -- statement directly, so no `change` makes the unifier unfold the polyline.
  serial_next_receiver (lowerPoints true 31) (31,8,5)
    (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
    (some (xm,.west p .entrance)) i hi (lower_reverse i hi)

/-- Only the successor lower role receives a private lower edge. -/
theorem routeRole_lowerEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (hface : roleTile q r (lowerDirection i hi).opposite =
      some (.route p (.lowerEdge true i.val))) :
    q = p ∧ r = .lowerFirst (lowerNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (lowerDirection i hi).opposite hface
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none
      j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf)
      (lowerDirection i hi).opposite
    exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (lowerDirection i hi).opposite
    exact False.elim (h hface)
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance))
        j i.val (lowerDirection i hi).opposite
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (lowerPoints true 31) (31,8,5)
          (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
          (some (xm,.west p .entrance)) i hi (by simp) (lowerEdge_injective p) hface)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance))
        j (.route p (.lowerEdge true i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf; simp)
        (lowerDirection i hi).opposite
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (lowerDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private lower edge has exactly the next source lower tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_lowerEdge_fibre (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    canonicalFanFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) =
      {roleTile p (.lowerFirst (lowerNext i hi))} := by
  have hr : routeRoleFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) =
      {roleTile p (.lowerFirst (lowerNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerFirst (lowerNext i hi)),
        lower_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.lowerEdge true i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (lowerDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.LowerFibre



end

-- source: Tile.Construction.Passes.Fan.MiddleFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem middleEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge false k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

/-- A lower private edge cannot be a head gate override. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.lowerEdge false k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.lowerEdge false k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- The serial lower route reverses every next-row edge. -/
theorem middle_receiver (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle (middleNext i hi)) (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val)) :=
  -- The role tile is the serial tile by definition; the term is checked against the
  -- statement directly, so no `change` makes the unifier unfold the polyline.
  serial_next_receiver (lowerPoints false 31) (31,8,5)
    (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
    (some (xm,.west p .entrance)) i hi (middle_reverse i hi)

/-- Only the successor lower role receives a private lower edge. -/
theorem routeRole_lowerEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (hface : roleTile q r (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val))) :
    q = p ∧ r = .lowerMiddle (middleNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (middleDirection i hi).opposite hface
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none
      j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf)
      (middleDirection i hi).opposite
    exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
        (some (xm,.west p .entrance))
        j i.val (middleDirection i hi).opposite
        (by simp) (middleEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerMiddle (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (lowerPoints false 31) (31,8,5)
          (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
          (some (xm,.west p .entrance)) i hi (by simp) (middleEdge_injective p) hface)
    · have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
        (some (xm,.west q .entrance))
        j (.route p (.lowerEdge false i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf; simp)
        (middleDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private lower edge has exactly the next source lower tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_middleEdge_fibre (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    canonicalFanFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
  have hr : routeRoleFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerMiddle (middleNext i hi)),
        middle_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.lowerEdge false i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (middleDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.MiddleFibre



end

-- source: Tile.Construction.Passes.Fan.LowerSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerFibre

theorem lower_outgoing (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    roleTile p (.lowerFirst i) (lowerDirection i hi) =
      some (.route p (.lowerEdge true i.val)) := by
  have hne : toward (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
    simpa only [lowerDirection,lowerNext] using lower_forward_ne_prior i hi
  simp [roleTile,serialTile,lowerDirection,lowerNext,hne,hi]

theorem lower_other_guard (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (d : Direction 3) (hd : d ≠ lowerDirection i hi) :
    nbr (lowerPosition i) d ∈ lowerOccupied i ∨
      roleTile p (.lowerFirst i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints true 31) i)
      (prior (lowerPoints true 31) (31,8,5) i)
  · left
    simpa only [hprior] using lower_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints true 31) i)
        (point (lowerPoints true 31) (lowerNext i hi)) := by
      simpa only [lowerDirection] using hd
    simp only [lowerNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,lowerNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst i)) (lowerDirection i hi) ↔
      t = roleTile p (.lowerFirst (lowerNext i hi)) := by
  rw [mem_incomingTiles,lower_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (lowerDirection i hi).opposite)
    (some (.route p (.lowerEdge true i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (lowerDirection i hi).opposite =
        some (.route p (.lowerEdge true i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) := by
      rw [canonical_lowerEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true i.val),hface,rfl,hpos _⟩

theorem lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (lowerOccupied i)
      ⟨lowerMove p i,lowerDirection i hi,lowerMove p (lowerNext i hi)⟩ := by
  refine ⟨lower_neighbor i hi,lower_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases lower_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem lowerOccupied_succ (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerOccupied (lowerNext i hi) =
      insert (lowerPosition i) (lowerOccupied i) := by
  simp only [lowerOccupied,lowerNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : lowerPositionNat i.val = lowerPosition i := by
    simp only [lowerPositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

theorem lowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints true 31).length) :
    lowerMoveNat p k = lowerMove p ⟨k,hk⟩ := by
  simp [lowerMoveNat,hk]

end Tile.Construction.Passes.Fan.LowerSteps



end

-- source: Tile.Construction.Passes.Fan.MiddleSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleFibre

theorem middle_outgoing (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle i) (middleDirection i hi) =
      some (.route p (.lowerEdge false i.val)) := by
  have hne : toward (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
    simpa only [middleDirection,middleNext] using middle_forward_ne_prior i hi
  simp [roleTile,serialTile,middleDirection,middleNext,hne,hi]

theorem middle_other_guard (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (d : Direction 3) (hd : d ≠ middleDirection i hi) :
    nbr (middlePosition i) d ∈ middleOccupied i ∨
      roleTile p (.lowerMiddle i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints false 31) i)
      (prior (lowerPoints false 31) (31,8,5) i)
  · left
    simpa only [hprior] using middle_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints false 31) i)
        (point (lowerPoints false 31) (middleNext i hi)) := by
      simpa only [middleDirection] using hd
    simp only [middleNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,middleNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle i)) (middleDirection i hi) ↔
      t = roleTile p (.lowerMiddle (middleNext i hi)) := by
  rw [mem_incomingTiles,middle_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (middleDirection i hi).opposite)
    (some (.route p (.lowerEdge false i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (middleDirection i hi).opposite =
        some (.route p (.lowerEdge false i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_middleEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) := by
      rw [canonical_middleEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge false i.val),hface,rfl,hpos _⟩

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied i)
      ⟨middleLowerMove p i,middleDirection i hi,middleLowerMove p (middleNext i hi)⟩ := by
  refine ⟨middle_neighbor i hi,middle_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middle_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem middleOccupied_succ (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleOccupied (middleNext i hi) =
      insert (middlePosition i) (middleOccupied i) := by
  simp only [middleOccupied,middleNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : middlePositionNat i.val = middlePosition i := by
    simp only [middlePositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

theorem middleLowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints false 31).length) :
    middleLowerMoveNat p k = middleLowerMove p ⟨k,hk⟩ := by
  simp [middleLowerMoveNat,hk]

end Tile.Construction.Passes.Fan.MiddleSteps



end

-- source: Tile.Construction.Passes.Fan.HeadRanges
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRanges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadSegments

theorem headMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (headPoints (-1)).length) :
    headMoveNat p k = headMove p ⟨k,hk⟩ := by
  simp [headMoveNat,hk]

end Tile.Construction.Passes.Fan.HeadRanges



end

-- source: Tile.Construction.Passes.Fan.LowerWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem lowerLast_position : lowerPosition lowerLast = pos 30 8 5 := by decide +kernel

theorem lowerLast_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerLast) xm = some (.west p .entrance) := by
  cases p <;> decide +kernel

theorem lowerLast_next (p : Parity) :
    nbr (lowerPosition lowerLast) xm = (westMove p 0).1 := by
  rw [lowerLast_position]
  change nbr (pos 30 8 5) xm = pos 29 8 5
  decide +kernel

theorem lowerLast_next_fresh (p : Parity) :
    (westMove p 0).1 ∉ lowerOccupied lowerLast := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hbad : pos 29 8 5 = pos 31 8 5 := by
      simpa [westMove] using hparent
    exact (by decide +kernel : pos 29 8 5 ≠ pos 31 8 5) hbad
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlen : j < (lowerPoints true 31).length := by
      have hlt : j < lowerLast.val := Finset.mem_range.mp hj
      have hl := lowerLast.isLt
      omega
    have hpt : (point (lowerPoints true 31) ⟨j,hjlen⟩).1 ≥ 30 :=
      lower_point_x_ge _ (List.getElem_mem hjlen)
    have hx := congrFun he 0
    simp [westMove,lowerPositionNat,hjlen,lowerPosition,pos] at hx
    omega

theorem lowerLast_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerLast)) xm ↔
      t = westTile p 0 := by
  rw [mem_incomingTiles,lowerLast_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .entrance))) ↔ _
  have hf : canonicalFanFamily.fibre xp (some (.west p .entrance)) =
      {westTile p 0} := by
    simpa [westIncoming] using canonical_west_fibre p 0
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .entrance) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .entrance,hface,rfl,hpos _⟩

theorem lowerLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (lowerPosition lowerLast) d ∈ lowerOccupied lowerLast ∨
      roleTile p (.lowerFirst lowerLast) d = none := by
  by_cases hz : d = zm
  · left
    subst d
    have hprior : toward (point (lowerPoints true 31) lowerLast)
        (prior (lowerPoints true 31) (31,8,5) lowerLast) = zm := by decide +kernel
    simpa only [hprior] using lower_prior_occupied lowerLast
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hz rfl)
      | (cases p <;> decide +kernel)

theorem lowerLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (lowerOccupied lowerLast)
      ⟨lowerMove p lowerLast,xm,westMove p 0⟩ := by
  refine ⟨lowerLast_next p,lowerLast_next_fresh p,?_,?_⟩
  -- Expose the role tile syntactically: left as `(⟨lowerMove p lowerLast, ..⟩ :
  -- SingletonRow).current.2`
  -- the unifier unfolds `roleTile` instead, and with it the whole polyline.
  all_goals dsimp only [lowerMove, westMove]
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerLast_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases lowerLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.LowerWestJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint

theorem middleLast_position : middlePosition middleLast = pos 30 8 5 := by decide +kernel

theorem middleLast_outgoing (p : Parity) :
    roleTile p (.lowerMiddle middleLast) xm = some (.west p .entrance) := by
  cases p <;> decide +kernel

theorem middleLast_next (p : Parity) :
    nbr (middlePosition middleLast) xm = (westMove p 0).1 := by
  rw [middleLast_position]
  change nbr (pos 30 8 5) xm = pos 29 8 5
  decide +kernel

theorem middleLast_next_fresh (p : Parity) :
    (westMove p 0).1 ∉ middleOccupied middleLast := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hbad : pos 29 8 5 = pos 31 8 5 := by
      simpa [westMove] using hparent
    exact (by decide +kernel : pos 29 8 5 ≠ pos 31 8 5) hbad
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlen : j < (lowerPoints false 31).length := by
      have hlt : j < middleLast.val := Finset.mem_range.mp hj
      have hl := middleLast.isLt
      omega
    have hpt : (point (lowerPoints false 31) ⟨j,hjlen⟩).1 ≥ 30 :=
      middle_point_x_ge _ (List.getElem_mem hjlen)
    have hx := congrFun he 0
    simp [westMove,middlePositionNat,hjlen,middlePosition,pos] at hx
    omega

theorem middleLast_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle middleLast)) xm ↔
      t = westTile p 0 := by
  rw [mem_incomingTiles,middleLast_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .entrance))) ↔ _
  have hf : canonicalFanFamily.fibre xp (some (.west p .entrance)) =
      {westTile p 0} := by
    simpa [westIncoming] using canonical_west_fibre p 0
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .entrance) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .entrance,hface,rfl,hpos _⟩

theorem middleLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (middlePosition middleLast) d ∈ middleOccupied middleLast ∨
      roleTile p (.lowerMiddle middleLast) d = none := by
  by_cases hz : d = zm
  · left
    subst d
    have hprior : toward (point (lowerPoints false 31) middleLast)
        (prior (lowerPoints false 31) (31,8,5) middleLast) = zm := by decide +kernel
    simpa only [hprior] using middle_prior_occupied middleLast
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hz rfl)
      | (cases p <;> decide +kernel)

theorem middleLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied middleLast)
      ⟨middleLowerMove p middleLast,xm,westMove p 0⟩ := by
  refine ⟨middleLast_next p,middleLast_next_fresh p,?_,?_⟩
  -- Expose the role tile syntactically: left as `(⟨middleLowerMove p middleLast, ..⟩ :
  -- SingletonRow).current.2`
  -- the unifier unfolds `roleTile` instead, and with it the whole polyline.
  all_goals dsimp only [middleLowerMove, westMove]
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (middleLast_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middleLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.MiddleWestJoint



end

-- source: Tile.Construction.Passes.Fan.WestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem lowerAll_x_ge (q : Position 3) (hq : q ∈ lowerAllOccupied) :
    30 ≤ q 0 := by
  rcases Finset.mem_insert.mp hq with hlast | hrest
  · rw [hlast,lowerLast_position]
    decide
  · rcases Finset.mem_insert.mp hrest with hparent | hprior
    · rw [hparent]
      decide
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
      have hjlen : j < (lowerPoints true 31).length := by
        have hjlt : j < lowerLast.val := Finset.mem_range.mp hj
        have hl := lowerLast.isLt
        omega
      have hpt := lower_point_x_ge
        (point (lowerPoints true 31) ⟨j,hjlen⟩) (List.getElem_mem hjlen)
      rw [← he]
      simpa [lowerPositionNat,hjlen,lowerPosition,pos] using hpt

theorem westPosition_x_lt (i : Fin 30) : (westPosition i) 0 < 30 := by
  simp [westPosition,westMove,pos]
  omega

theorem westPosition_inj : Function.Injective westPosition := by
  intro i j h
  exact west_position_injective 31 (by simpa [westPosition,westMove] using h)

theorem westPosition_next (i : Fin 30) (hi : i.val+1 < 30) :
    nbr (westPosition i) xm = westPosition ⟨i.val+1,hi⟩ := by
  simpa [westPosition,westMove] using west_position_next 31 i hi

theorem west_next_fresh (i : Fin 30) (hi : i.val+1 < 30) :
    westPosition ⟨i.val+1,hi⟩ ∉ westOccupied i := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := lowerAll_x_ge _ hlower
    have hx' := westPosition_x_lt ⟨i.val+1,hi⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hpos : westPosition ⟨j,hjlen⟩ = westPosition ⟨i.val+1,hi⟩ := by
      simpa [westPositionNat,hjlen] using he
    have heq := westPosition_inj hpos
    have hv := congrArg Fin.val heq
    simp only [Fin.val_mk] at hv
    omega

theorem west_prev_occupied (i : Fin 30) :
    nbr (westPosition i) xp ∈ westOccupied i := by
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have hparent : nbr (westPosition 0) xp = lowerPosition lowerLast := by
      rw [lowerLast_position]
      decide
    rw [hparent]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · let j : Fin 30 := ⟨i.val-1,by omega⟩
    have hjlt : j.val < i.val := by dsimp [j]; omega
    have hprev : nbr (westPosition i) xp = westPosition j := by
      have hjnext : j.val+1 < 30 := by dsimp [j]; omega
      have hstep := westPosition_next j hjnext
      have hidx : (⟨j.val+1,hjnext⟩ : Fin 30) = i := Fin.ext (by dsimp [j]; omega)
      rw [hidx] at hstep
      have hback := nbr_nbr_opposite (westPosition j) xm
      rw [hstep] at hback
      simpa [Direction.opposite,AxisSign.opposite,xm,xp] using hback
    rw [hprev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_range.mpr hjlt,?_⟩
    simp [westPositionNat,j.isLt]

theorem westOccupied_succ (i : Fin 30) (hi : i.val+1 < 30) :
    westOccupied ⟨i.val+1,hi⟩ = insert (westPosition i) (westOccupied i) := by
  simp only [westOccupied,Fin.val_mk,Finset.range_add_one,Finset.image_insert]
  have he : westPositionNat i.val = westPosition i := by
    simp [westPositionNat,i.isLt]
  rw [he]
  simp [Finset.union_comm,Finset.insert_union]

theorem west_localStep_source (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val+1 < 30) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied i)
      ⟨westMove p i,xm,westMove p ⟨i.val+1,hi⟩⟩ := by
  have hnext := west_next_fresh i hi
  have hprev := west_prev_occupied i
  have h := west_localStep S hstock hpos p i hi
    (westPosition i) (westOccupied i)
    (by simpa [westPosition_next i hi] using hnext) hprev
  rw [westPosition_next i hi] at h
  simpa [westPosition,westMove] using h

end Tile.Construction.Passes.Fan.WestRoute



end

-- source: Tile.Construction.Passes.Fan.MiddleWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem middleAll_x_ge (q : Position 3) (hq : q ∈ middleAllOccupied) :
    30 ≤ q 0 := by
  rcases Finset.mem_insert.mp hq with hlast | hrest
  · rw [hlast,middleLast_position]
    decide
  · rcases Finset.mem_insert.mp hrest with hparent | hprior
    · rw [hparent]
      decide
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
      have hjlen : j < (lowerPoints false 31).length := by
        have hjlt : j < middleLast.val := Finset.mem_range.mp hj
        have hl := middleLast.isLt
        omega
      have hpt := middle_point_x_ge
        (point (lowerPoints false 31) ⟨j,hjlen⟩) (List.getElem_mem hjlen)
      rw [← he]
      simpa [middlePositionNat,hjlen,middlePosition,pos] using hpt

theorem westPosition_x_lt (i : Fin 30) : (westPosition i) 0 < 30 := by
  simp [westPosition,westMove,pos]
  omega

theorem westPosition_inj : Function.Injective westPosition := by
  intro i j h
  exact west_position_injective 31 (by simpa [westPosition,westMove] using h)

theorem westPosition_next (i : Fin 30) (hi : i.val+1 < 30) :
    nbr (westPosition i) xm = westPosition ⟨i.val+1,hi⟩ := by
  simpa [westPosition,westMove] using west_position_next 31 i hi

theorem west_next_fresh (i : Fin 30) (hi : i.val+1 < 30) :
    westPosition ⟨i.val+1,hi⟩ ∉ westOccupied i := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hx' := westPosition_x_lt ⟨i.val+1,hi⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hpos : westPosition ⟨j,hjlen⟩ = westPosition ⟨i.val+1,hi⟩ := by
      simpa [westPositionNat,hjlen] using he
    have heq := westPosition_inj hpos
    have hv := congrArg Fin.val heq
    simp only [Fin.val_mk] at hv
    omega

theorem west_prev_occupied (i : Fin 30) :
    nbr (westPosition i) xp ∈ westOccupied i := by
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have hparent : nbr (westPosition 0) xp = middlePosition middleLast := by
      rw [middleLast_position]
      decide
    rw [hparent]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · let j : Fin 30 := ⟨i.val-1,by omega⟩
    have hjlt : j.val < i.val := by dsimp [j]; omega
    have hprev : nbr (westPosition i) xp = westPosition j := by
      have hjnext : j.val+1 < 30 := by dsimp [j]; omega
      have hstep := westPosition_next j hjnext
      have hidx : (⟨j.val+1,hjnext⟩ : Fin 30) = i := Fin.ext (by dsimp [j]; omega)
      rw [hidx] at hstep
      have hback := nbr_nbr_opposite (westPosition j) xm
      rw [hstep] at hback
      simpa [Direction.opposite,AxisSign.opposite,xm,xp] using hback
    rw [hprev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_range.mpr hjlt,?_⟩
    simp [westPositionNat,j.isLt]

theorem westOccupied_succ (i : Fin 30) (hi : i.val+1 < 30) :
    westOccupied ⟨i.val+1,hi⟩ = insert (westPosition i) (westOccupied i) := by
  simp only [westOccupied,Fin.val_mk,Finset.range_add_one,Finset.image_insert]
  have he : westPositionNat i.val = westPosition i := by
    simp [westPositionNat,i.isLt]
  rw [he]
  simp [Finset.union_comm,Finset.insert_union]

theorem west_localStep_source (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val+1 < 30) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied i)
      ⟨westMove p i,xm,westMove p ⟨i.val+1,hi⟩⟩ := by
  have hnext := west_next_fresh i hi
  have hprev := west_prev_occupied i
  have h := west_localStep S hstock hpos p i hi
    (westPosition i) (westOccupied i)
    (by simpa [westPosition_next i hi] using hnext) hprev
  rw [westPosition_next i hi] at h
  simpa [westPosition,westMove] using h

end Tile.Construction.Passes.Fan.MiddleWestRoute



end

-- source: Tile.Construction.Passes.Fan.WestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.WestRoute

theorem westLast_next (p : Parity) :
    nbr (westPosition 29) xm = (middleMove p).1 := by
  change nbr (pos 0 8 5) xm = pos (-1) 8 5
  decide

theorem westLast_next_fresh (p : Parity) :
    (middleMove p).1 ∉ westOccupied 29 := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := lowerAll_x_ge _ hlower
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    rw [hmid] at hx
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < 29 := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hx : 0 ≤ (westPosition ⟨j,hjlen⟩) 0 := by
      simp [westPosition,westMove,pos]
      omega
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    have hx' := congrFun he 0
    simp [westPositionNat,hjlen] at hx'
    omega

theorem westLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (westPosition 29) d ∈ westOccupied 29 ∨
      westTile p 29 d = none := by
  by_cases hp : d = xp
  · left
    subst d
    exact west_prev_occupied 29
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hp rfl)
      | (cases p <;> decide)

theorem westLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied 29)
      ⟨westMove p 29,xm,middleMove p⟩ := by
  refine ⟨westLast_next p,westLast_next_fresh p,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_arrive_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases westLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.WestForkJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleWestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.MiddleWestRoute

theorem westLast_next (p : Parity) :
    nbr (westPosition 29) xm = (middleMove p).1 := by
  change nbr (pos 0 8 5) xm = pos (-1) 8 5
  decide

theorem westLast_next_fresh (p : Parity) :
    (middleMove p).1 ∉ westOccupied 29 := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    rw [hmid] at hx
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < 29 := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hx : 0 ≤ (westPosition ⟨j,hjlen⟩) 0 := by
      simp [westPosition,westMove,pos]
      omega
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    have hx' := congrFun he 0
    simp [westPositionNat,hjlen] at hx'
    omega

theorem westLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (westPosition 29) d ∈ westOccupied 29 ∨
      westTile p 29 d = none := by
  by_cases hp : d = xp
  · left
    subst d
    exact west_prev_occupied 29
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hp rfl)
      | (cases p <;> decide)

theorem westLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied 29)
      ⟨westMove p 29,xm,middleMove p⟩ := by
  refine ⟨westLast_next p,westLast_next_fresh p,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_arrive_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases westLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.MiddleWestForkJoint



end

-- source: Tile.Construction.Passes.Fan.LowerWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestRoute

open Tile.Construction.Passes.Fan.WestForkJoint

theorem westMoveNat_eq (p : Parity) (k : Nat) (hk : k < 30) :
    westMoveNat p k = westMove p ⟨k,hk⟩ := by
  simp [westMoveNat,hk]

theorem west_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat) (hk : k < 30)
    (hbound : k+n = 30) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (westOccupied ⟨k,hk⟩)
      ((List.range' k n).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk29 : k = 29 := by omega
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied 29) ⟨westMoveNat p 29,out,middleMove p⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (westMoveNat p 29).1 (westOccupied 29)) [middleMove p]
      exact ⟨⟨xm,by simpa [westMoveNat_eq p 29 (by omega)] using
        westLast_localStep S hstock hpos p⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied ⟨k,hk⟩)
        ⟨westMoveNat p k,out,westMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < 30 := by omega
        refine ⟨xm,?_⟩
        simpa only [westMoveNat_eq p k hk,westMoveNat_eq p (k+1) hk1]
          using west_localStep_source S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < 30 := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := westOccupied_succ ⟨k,hk⟩ hk1
        rw [westMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (westPosition ⟨k,hk⟩) (westOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem west_full_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) lowerAllOccupied
      ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  have h := west_suffix_route S hstock hpos p 30 0 (by omega) (by omega) (by omega)
  simpa [westOccupied,lowerAllOccupied] using h

theorem lower_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (lowerPoints true 31).length)
    (hbound : k+n = (lowerPoints true 31).length) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (lowerOccupied ⟨k,hk⟩)
      ((List.range' k n).map (lowerMoveNat p) ++
        (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hkLast : k = lowerLast.val := by
        have hl := lowerLast.isLt
        dsimp [lowerLast] at hl ⊢
        omega
      have hindex : (⟨k,hk⟩ : Fin (lowerPoints true 31).length) =
          lowerLast := Fin.ext hkLast
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (lowerOccupied ⟨lowerLast.val,hk⟩)
        ⟨lowerMoveNat p lowerLast.val,out,westMoveNat p 0⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerMoveNat p lowerLast.val).1
            (lowerOccupied ⟨lowerLast.val,hk⟩))
          ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p])
      constructor
      · refine ⟨xm,?_⟩
        simpa [hindex,lowerMoveNat_eq p lowerLast.val hk,
          westMoveNat_eq p 0 (by omega)] using
          lowerLast_localStep S hstock hpos p
      · have hroute := west_full_route S hstock hpos p
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerPosition lowerLast)
            (lowerOccupied lowerLast)) _ at hroute
        simpa [hindex,lowerMoveNat_eq p lowerLast.val hk,lowerMove,
          westMoveNat_eq p 0 (by omega)] using hroute
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (lowerOccupied ⟨k,hk⟩)
        ⟨lowerMoveNat p k,out,lowerMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (lowerPoints true 31).length := by omega
        refine ⟨lowerDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [lowerMoveNat_eq p k hk,lowerMoveNat_eq p (k+1) hk1,
          lowerNext] using lower_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (lowerPoints true 31).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := lowerOccupied_succ ⟨k,hk⟩ hk1
        rw [lowerMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerPosition ⟨k,hk⟩) (lowerOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem lowerWestRoute_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      (lowerOccupied ⟨1,by decide +kernel⟩) (lowerWestRoute p) := by
  -- The polyline length is a closed fact checked once by the kernel; the suffix lemma is
  -- applied at the literal length, so elaboration never evaluates the polyline.
  have hL : (lowerPoints true 31).length = 141 := by decide +kernel
  have h := lower_suffix_route S hstock hpos p 140 1 (by rw [hL]; decide) (by rw [hL]) (by decide)
  have hr : lowerWestRoute p = (List.range' 1 140).map (lowerMoveNat p) ++
      (List.range' 0 30).map (westMoveNat p) ++ [middleMove p] := by
    simp only [lowerWestRoute, hL]
  rw [hr]
  exact h

end Tile.Construction.Passes.Fan.LowerWestRoute



end

-- source: Tile.Construction.Passes.Fan.MiddleWestFullRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

theorem westMoveNat_eq (p : Parity) (k : Nat) (hk : k < 30) :
    westMoveNat p k = westMove p ⟨k,hk⟩ := by
  simp [westMoveNat,hk]

theorem west_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat) (hk : k < 30)
    (hbound : k+n = 30) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (westOccupied ⟨k,hk⟩)
      ((List.range' k n).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk29 : k = 29 := by omega
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied 29) ⟨westMoveNat p 29,out,middleMove p⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (westMoveNat p 29).1 (westOccupied 29)) [middleMove p]
      exact ⟨⟨xm,by simpa [westMoveNat_eq p 29 (by omega)] using
        westLast_localStep S hstock hpos p⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied ⟨k,hk⟩)
        ⟨westMoveNat p k,out,westMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < 30 := by omega
        refine ⟨xm,?_⟩
        simpa only [westMoveNat_eq p k hk,westMoveNat_eq p (k+1) hk1]
          using west_localStep_source S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < 30 := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := westOccupied_succ ⟨k,hk⟩ hk1
        rw [westMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (westPosition ⟨k,hk⟩) (westOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem west_full_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) middleAllOccupied
      ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  have h := west_suffix_route S hstock hpos p 30 0 (by omega) (by omega) (by omega)
  simpa [westOccupied,middleAllOccupied] using h

theorem middle_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (lowerPoints false 31).length)
    (hbound : k+n = (lowerPoints false 31).length) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (middleOccupied ⟨k,hk⟩)
      ((List.range' k n).map (middleLowerMoveNat p) ++
        (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hkLast : k = middleLast.val := by
        have hl := middleLast.isLt
        dsimp [middleLast] at hl ⊢
        omega
      have hindex : (⟨k,hk⟩ : Fin (lowerPoints false 31).length) =
          middleLast := Fin.ext hkLast
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨middleLast.val,hk⟩)
        ⟨middleLowerMoveNat p middleLast.val,out,westMoveNat p 0⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (middleLowerMoveNat p middleLast.val).1
            (middleOccupied ⟨middleLast.val,hk⟩))
          ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p])
      constructor
      · refine ⟨xm,?_⟩
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,
          westMoveNat_eq p 0 (by omega)] using
          middleLast_localStep S hstock hpos p
      · have hroute := west_full_route S hstock hpos p
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition middleLast)
            (middleOccupied middleLast)) _ at hroute
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,middleLowerMove,
          westMoveNat_eq p 0 (by omega)] using hroute
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨k,hk⟩)
        ⟨middleLowerMoveNat p k,out,middleLowerMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        refine ⟨middleDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [middleLowerMoveNat_eq p k hk,middleLowerMoveNat_eq p (k+1) hk1,
          middleNext] using middle_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := middleOccupied_succ ⟨k,hk⟩ hk1
        rw [middleLowerMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition ⟨k,hk⟩) (middleOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem middleWestRoute_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      (middleOccupied ⟨0,by decide +kernel⟩) (middleWestRoute p) := by
  -- The polyline length is a closed fact checked once by the kernel; the suffix lemma is
  -- applied at the literal length, so elaboration never evaluates the polyline.
  have hL : (lowerPoints false 31).length = 137 := by decide +kernel
  have h := middle_suffix_route S hstock hpos p 137 0 (by rw [hL]; decide) (by rw [hL]) (by decide)
  have hr : middleWestRoute p = (List.range' 0 137).map (middleLowerMoveNat p) ++
      (List.range' 0 30).map (westMoveNat p) ++ [middleMove p] := by
    simp only [middleWestRoute, hL]
  rw [hr]
  exact h

end Tile.Construction.Passes.Fan.MiddleWestFullRoute



end

-- source: Tile.Construction.Passes.Fan.LowerWestConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestForkJoint

open Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.Construction.Passes.Fan.ReleaseLowerHandoff

theorem lowerWestPrefix_exit (p : Parity) :
    lowerWestPrefix p ++ [middleMove p] = lowerWestRoute p := by
  simp only [lowerWestPrefix,lowerWestRoute,List.append_assoc]

theorem lowerWestPrefix_first (p : Parity) :
    ∃ rest, lowerWestPrefix p = lowerSecond p :: rest := by
  have hlen : 0 < (lowerPoints true 31).length - 1 := by decide +kernel
  let rest := ((List.range' 2 ((lowerPoints true 31).length-2)).map
    (lowerMoveNat p)) ++ (List.range' 0 30).map (westMoveNat p)
  refine ⟨rest,?_⟩
  have hlen' : ((lowerPoints true 31).length-1) =
      ((lowerPoints true 31).length-2)+1 := by omega
  simp only [lowerWestPrefix,rest]
  rw [hlen',List.range'_succ,List.map_cons]
  have hfirst : lowerMoveNat p 1 = lowerSecond p := by
    cases p <;> decide +kernel
  rw [hfirst]
  congr 1

end Tile.Construction.Passes.Fan.LowerWestConsumer



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline (lowerPosition)

open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat lowerMove)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)

theorem middle_lower_piece_eq_route (p : Parity) :
    lowerPiece p false 31 =
      (List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints false 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,middleLowerMoveNat,hlen,
      middleLowerMove,roleTile,middlePosition,point]

theorem first_lower_piece_eq_route (p : Parity) :
    lowerPiece p true 31 =
      (List.range' 0 (lowerPoints true 31).length).map (lowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints true 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,lowerMoveNat,hlen,
      lowerMove,roleTile,lowerPosition,point]

theorem middle_west_piece_eq_route (p : Parity) :
    westRoutePiece p 31 =
      (List.range' 0 30).map (westMoveNat p) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    have hlen : i < 30 := by simpa [westRoutePiece] using hi
    simp [westRoutePiece,westMoveNat,hlen,westMove]

theorem middle_west_piece_shift (p : Parity) (x : Int) :
    westRoutePiece p x =
      (westRoutePiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    simp [westRoutePiece,translateMove,Position.translate,pos]
    omega

theorem middle_segment_one_eq_route (p : Parity) :
    segmentPiece p false 1 = middleWestRoute p := by
  simp only [segmentPiece,routeColumn]
  change lowerPiece p false 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = middleWestRoute p
  rw [middle_lower_piece_eq_route,middle_west_piece_eq_route]
  rfl

theorem first_segment_one_eq_tail (p : Parity) :
    segmentPiece p true 1 = lowerMoveNat p 0 :: lowerWestRoute p := by
  have hlen : 0 < (lowerPoints true 31).length := by decide +kernel
  have hlen' : (lowerPoints true 31).length =
      (lowerPoints true 31).length - 1 + 1 := by omega
  have hrange : ((List.range' 0 (lowerPoints true 31).length).map
      (lowerMoveNat p)) =
      lowerMoveNat p 0 ::
        ((List.range' 1 ((lowerPoints true 31).length-1)).map
          (lowerMoveNat p)) := by
    conv_lhs => rw [hlen']
    rw [List.range'_succ,List.map_cons]
  simp only [segmentPiece,routeColumn]
  change lowerPiece p true 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = _
  rw [first_lower_piece_eq_route,middle_west_piece_eq_route,hrange]
  simp only [List.cons_append,List.append_assoc,lowerWestRoute]
  rfl

attribute [local irreducible] Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity



end

-- source: Tile.Construction.Passes.Fan.MiddleForkLowerFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem middleFirst_receiver (p : Parity) :
    roleTile p (.lowerMiddle middleFirstIndex) zp =
      some (.route p (.lowerStart false)) := by
  cases p <;> decide +kernel

theorem middleFirst_later_ne_start (p : Parity)
    (j : Fin (lowerPoints false 31).length) (hj : j.val ≠ 0) :
    roleTile p (.lowerMiddle j) zp ≠
      some (.route p (.lowerStart false)) := by
  intro hface
  simp only [roleTile,serialTile] at hface
  split_ifs at hface <;> simp_all

/-- In the route role grammar, only the first lower row receives the
tail-fork's selected lowerStart port on `zp`. -/
theorem routeRole_middleStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zp = some (.route p (.lowerStart false))) :
    q = p ∧ r = .lowerMiddle middleFirstIndex := by
  cases r with
  | lowerMiddle j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = middleFirstIndex := Fin.ext hj
        exact ⟨rfl, congrArg Role.lowerMiddle he⟩
      · exact False.elim (middleFirst_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
        (some (xm,.west q .entrance)) j (.route p (.lowerStart false))
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf; simp) zp
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p (.lowerStart false))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p (.lowerStart false))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.lowerStart false)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) zp
    simp only [roleTile,headTile,if_pos rfl] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => exact False.elim (h (by simpa only [hb] using hface))
    | some bay => simp only [hb] at hface; cases hface
  | tailFork => simp [roleTile,tailForkTile,zp,xp,zm] at hface
  | middleFork => simp [roleTile,middleForkTile,zp,xp,zm] at hface
  | west j => simp [roleTile,westTile,zp,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zp,zm] at hface

/-- The selected lower port has exactly one physical receiver in the
canonical FAN-local stock. -/
theorem canonical_middleStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zp (some (.route p (.lowerStart false))) =
      {roleTile p (.lowerMiddle middleFirstIndex)} := by
  have hr : routeRoleFamily.fibre zp (some (.route p (.lowerStart false))) =
      {roleTile p (.lowerMiddle middleFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_middleStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
        (.lowerMiddle middleFirstIndex),middleFirst_receiver p⟩
  have hs : stationFamily.fibre zp (some (.route p (.lowerStart false))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zp p (.lowerStart false) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zp (some (.route p (.lowerStart false))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zp = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.MiddleForkLowerFibre



end

-- source: Tile.Construction.Passes.Fan.MiddleForkHeadFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkHeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

theorem head_later_ne_start (p : Parity)
    (j : Fin (headPoints (-1)).length) (hj : j.val ≠ 0) :
    roleTile p (.head j) zm ≠ some (.route p .upperStart) := by
  intro hface
  simp only [roleTile,headTile] at hface
  have hz : zm ≠ zp := by decide
  simp only [hz,↓reduceIte] at hface
  simp only [serialTile] at hface
  split_ifs at hface <;> simp_all

theorem routeRole_upperStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zm = some (.route p .upperStart)) :
    q = p ∧ r = .head headFirstIndex := by
  cases r with
  | head j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = headFirstIndex := Fin.ext hj
        exact ⟨rfl,congrArg Role.head he⟩
      · exact False.elim (head_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun k => .route q (.headEdge k)) none
        j (.route p .upperStart)
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf) zm
      have hs : serialTile (headPoints (-1)) (-1,8,5)
          (.route q .upperStart) (fun k => .route q (.headEdge k)) none j zm =
            some (.route p .upperStart) := by
        simpa [roleTile,headTile,zm,zp] using hface
      exact False.elim (h hs)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile,zm,zp,xp] at hface
  | middleFork => simp [roleTile,middleForkTile,zm,zp,xp] at hface
  | west j => simp [roleTile,westTile,zm,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zm,zp] at hface

theorem canonical_upperStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
  have hr : routeRoleFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_upperStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p (.head headFirstIndex),
        headFirst_receiver p⟩
  have hs : stationFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zm p .upperStart t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_middle_head_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (middleForkTile p) zp ↔
      t = roleTile p (.head headFirstIndex) := by
  have hface : middleForkTile p zp = some (.route p .upperStart) := by
    cases p <;> decide
  rw [mem_incomingTiles,hface]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zm)
    (some (.route p .upperStart))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t zm = some (.route p .upperStart) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [canonical_upperStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) := by
      rw [canonical_upperStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .upperStart,hrecv,rfl,hpos _⟩

end Tile.Construction.Passes.Fan.MiddleForkHeadFibre



end

-- source: Tile.Construction.Passes.Fan.SegmentTranslation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentTranslation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddleSegmentIdentity

theorem lower_piece_shift (p : Parity) (first : Bool) (x : Int) :
    lowerPiece p first x =
      (lowerPiece p first 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece,lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints first 31).length := by
      simpa [lowerPiece,serialPiece,lowerPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := lowerPoints_shiftX first 31 (x-31)
    rw [hx] at hpoints
    have hpoint : point (lowerPoints first x) ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩ =
        shiftX (x-31) (point (lowerPoints first 31) ⟨i,hbase⟩) := by
      simp [point,hpoints]
    simp only [lowerPiece,serialPiece,List.getElem_map,List.getElem_finRange]
    simp only [translateMove,Prod.mk.injEq]
    constructor
    · simp [hpoint,shiftX,Position.translate,pos]
      omega
    · exact lowerTile_eq p first x ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩

theorem segment_piece_shift (p : Parity) (first : Bool) (j : Nat) :
    segmentPiece p first j =
      (segmentPiece p first 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [lower_piece_shift p first (routeColumn j),
    middle_west_piece_shift p (routeColumn j)]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

end Tile.Construction.Passes.Fan.SegmentTranslation



end

-- source: Tile.Construction.Passes.Fan.MiddleForkLowerStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerStep

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddleForkLowerFibre

theorem middleFork_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (middleForkTile p) zm ↔
      t = roleTile p (.lowerMiddle middleFirstIndex) := by
  rw [mem_incomingTiles]
  have hface : middleForkTile p zm =
      some (.route p (.lowerStart false)) := by cases p <;> decide
  rw [hface]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.lowerStart false)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hf : t zp = some (.route p (.lowerStart false)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart false))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hf⟩
    rw [canonical_middleStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart false))) := by
      rw [canonical_middleStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerStart false),hf,rfl,hpos _⟩

theorem middleFork_lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) middleForkBlockers
      ⟨(pos 31 8 5,middleForkTile p),zm,nextMiddleFirst p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · change pos 31 8 4 ∉ middleForkBlockers
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (middleFork_lower_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hxp : d = xp
    · left
      subst d
      change nbr (pos 31 8 5) xp ∈ middleForkBlockers
      decide
    by_cases hzp : d = zp
    · left
      subst d
      change nbr (pos 31 8 5) zp ∈ middleForkBlockers
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hxp (by decide))
      | exact False.elim (hzp (by decide))
      | (cases p <;> decide)

end Tile.Construction.Passes.Fan.MiddleForkLowerStep



end

-- source: Tile.Construction.Passes.Fan.MiddleForkStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.MiddleForkHeadFibre

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestForkJoint

open Tile.Construction.Passes.Fan.HeadRanges

open Tile.Construction.Passes.Fan.HeadSegments

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) middleOccupied
      ⟨middleMove p,zp,headMoveNat p 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  -- Closed position facts: checked by the kernel per parity, never by the unifier
  -- (a `change` to the literal positions made it evaluate the head polyline).
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    have hhead : (headMoveNat p 0).2 = roleTile p (.head headFirstIndex) := by
      have h0 : 0 < (headPoints (-1)).length := by decide +kernel
      rw [headMoveNat_eq p 0 h0]
      change roleTile p (.head (⟨0,h0⟩ : Fin _)) =
        roleTile p (.head headFirstIndex)
      congr 1
    simpa only [middleMove,Finset.mem_singleton,hhead] using
      mem_middle_head_receivers_iff S hstock hpos p t
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos (-1) 8 5) xp ∈ middleOccupied
      decide +kernel
    by_cases hzm : d = zm
    · subst d
      left
      change nbr (pos (-1) 8 5) zm ∈ middleOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hxp (by decide +kernel))
      | exact False.elim (hzm (by decide +kernel))
      | (cases p <;> decide +kernel)

end Tile.Construction.Passes.Fan.MiddleForkStep



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentFirst
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentFirst

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleForkLowerFibre

open Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.Construction.Passes.Fan.MiddleForkLowerStep

theorem base_middle_first (p : Parity) :
    (middleWestRoute p).head? = some (nextMiddleFirst p) := by
  have hlen : 0 < (lowerPoints false 31).length := middleFirstIndex.isLt
  have hr : (List.range' 0 (lowerPoints false 31).length).head? = some 0 := by
    cases h : (lowerPoints false 31).length with
    | zero => omega
    | succ k => simp [List.range'_succ]
  have hne : ((List.range' 0 (lowerPoints false 31).length).map
      (middleLowerMoveNat p)) ≠ [] := by
    have hm : 0 < ((List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p)).length := by simpa using hlen
    intro he
    simp [he] at hm
  rw [middleWestRoute]
  rw [List.append_assoc]
  rw [List.head?_append_of_ne_nil _ hne,
    List.head?_map,hr]
  have hmove : middleLowerMoveNat p 0 = nextMiddleFirst p := by
    rw [middleLowerMoveNat_eq p 0 hlen]
    have hi : (⟨0,hlen⟩ : Fin (lowerPoints false 31).length) =
        middleFirstIndex := Fin.ext rfl
    rw [hi]
    change (middlePosition middleFirstIndex,
      roleTile p (.lowerMiddle middleFirstIndex)) = _
    have hp : middlePosition middleFirstIndex = pos 31 8 4 := by rfl
    simp only [nextMiddleFirst,hp]
  simpa [hmove]

end Tile.Construction.Passes.Fan.MiddleSegmentFirst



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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink stationOrigin_pos)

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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink stationOrigin_pos)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink stationOrigin_pos)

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

theorem fanFrame_turn : root.fanFrame.turn = Tile.Construction.Passes.Fan.String.outerFrame
    root.side := by
  rw [show root.fanFrame.turn = root.frame.turn from rfl, root.frame_eq,
    Tile.Construction.Passes.Fup.Links.cbpFrameIndex_eq_outerFrame]
  rfl

theorem fanWord_length_pos : 0 < root.fanWord.bits.length := by
  simp [Root.fanWord, Root.rawPhaseWord]

theorem tail_piece_shift (p : Parity) (x : Int) :
    Tile.Construction.Passes.Fan.Route.tailPiece p x =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Fan.Route.tailPiece,
      Tile.Construction.Passes.Fan.Route.serialPiece,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length]
  · intro i hi hj
    have hbase : i < (Tile.Construction.Passes.Fan.Route.tailPoints 31).length := by
      simpa [Tile.Construction.Passes.Fan.Route.tailPiece,
          Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX 31 (x-31)
    rw [hx] at hpoints
    have hpoint : Tile.Construction.Passes.Fan.Route.point
        (Tile.Construction.Passes.Fan.Route.tailPoints x) ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩ =
        Tile.Construction.Passes.Fan.StructuralTranslate.shiftX (x-31)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.tailPoints
              31) ⟨i, hbase⟩) := by
      simp [Tile.Construction.Passes.Fan.Route.point, hpoints]
    simp only [Tile.Construction.Passes.Fan.Route.tailPiece,
        Tile.Construction.Passes.Fan.Route.serialPiece, List.getElem_map,
      List.getElem_finRange]
    simp only [translateMove, Prod.mk.injEq]
    constructor
    · simp [hpoint, Tile.Construction.Passes.Fan.StructuralTranslate.shiftX, Position.translate,
        pos]
      omega
    · exact Tile.Construction.Passes.Fan.StructuralTranslate.tailTile_eq p x ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩

theorem range_succ_reverse (m : ℕ) :
    (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

theorem lowerMoveNat_zero (p : Parity) :
    Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0 =
      (pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  rw [Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat_eq p 0
    Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex.isLt]
  rfl

/-- The first lower cell of a segment normal form. -/
theorem segment_one_head (p : Parity) (first : Bool) :
    ∃ t, (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).head? = some (pos 31 8 4, t) ∧
      (first = false → t zp = some (.route p (.lowerStart false))) ∧
      (first = true → t = Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  cases first
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerMiddle Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirstIndex), ?_,
      fun _ => Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirst_receiver p, fun h => by
          cases h⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route,
      Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first]
    rfl
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex), ?_,
          (fun h => by cases h),
      fun _ => rfl⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail,
        List.head?_cons,
      lowerMoveNat_zero]

theorem segment_one_last (p : Parity) (first : Bool) :
    (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).getLast? =
      some (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  have h : Tile.Construction.Passes.Fan.Route.routeColumn 1 - 32 = -1 := by decide
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, h, List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

attribute [local irreducible] FCh

theorem reset_tail_eq (p : Parity) (L : ℕ) :
    Tile.Construction.Passes.Fan.Route.tailPiece p (32 * ((L - 1 : ℕ) : ℤ) + 31) ++
        [(pos (32 * ((L - 1 : ℕ) : ℤ) + 31) 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile
            p)] =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31 ++
          [(pos 31 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile p)]).map
        (translateMove (pos (32 * ((L - 1 : ℕ) : ℤ)) 0 0)) := by
  rw [tail_piece_shift p (32 * ((L - 1 : ℕ) : ℤ) + 31), List.map_append]
  have h : 32 * ((L - 1 : ℕ) : ℤ) + 31 - 31 = 32 * ((L - 1 : ℕ) : ℤ) := by ring
  rw [h]
  congr 1
  simp only [List.map_cons, List.map_nil, translateMove, List.cons.injEq, Prod.mk.injEq, and_true]
  funext a; fin_cases a <;> simp [pos, Position.translate_apply] <;> ring

end Root

end Tile.Construction.Passes.Fan.Links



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

-- source: Tile.Construction.Passes.Fan.OutgoingExitCapCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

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

/-- Physical prefix descent preserves the exact source of any FAN writer.
The statement uses the original FanWriter, not a new writer model. -/
theorem fan_prior_same_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (allowed : FanWriter root after.source)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [childSource] at allowed
      exact (allowed : False).elim
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Every literal prior cell has an actual earlier writer in the exact
same FAN source. This is a prefix producer, not final strip coverage. -/
theorem fan_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root), FanWriter root final.source →
      ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
        (hseed := hseed) final).prior,
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
        (writer : Dispatch.Occurrence),
        history.rank a < history.rank terminal ∧
        (T.1 a ha).source = .dispatch writer ∧
        writer.source = final.source ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final registered root allowed q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed p =>
      have initial := hseedC p href
      rw [registered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [registered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [oldPiece] at allowed
        exact (allowed : False).elim
      | dispatch before after successor =>
        have same := fan_prior_same_source root allowed q hq successor
        have beforeAllowed : FanWriter root before.source := same.symm ▸ allowed
        rcases dispatch_prior_step successor hq with prior | site
        · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root beforeAllowed q prior
          exact ⟨a, ha, writer, lt_trans earlier hp, hreg, hsource.trans same, hsite⟩
        · exact ⟨parent, hpN, before, hp, hparent, same, site.symm⟩

/-- At a completed literal FAN source, every listed source cell has an
actual same-source writer no later than the terminal registration. -/
theorem completed_fan_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (allowed : FanWriter root final.source)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = final.source ∧ writer.position = q := by
  have prefixMember : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt prefixMember with prior | current
  · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
      fan_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root allowed q prior
    exact ⟨a, ha, writer, earlier.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, rfl, current.symm⟩

end

end Tile.Construction.Passes.Fan.OutgoingExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingCoordinates

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

end Tile.Construction.Passes.Fan.OutgoingCoordinates

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

set_option autoImplicit false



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

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Passes.Fan.OutReadStopCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutReadStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

section Actual

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.OutgoingExitCapCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fanReset_join_station {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (join : Dispatch.PieceJoin source (.fanReset root live)) :
    ∃ column : Fin root.fanWord.bits.length,
      source = .fanStation root column ∧ column.val + 1 = root.fanWord.bits.length := by
  cases join with
  | fanReset _ c last _ => exact ⟨c, rfl, last⟩

theorem fanStation_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    ∃ previous : Fin root.fanWord.bits.length,
      source = .fanStation root previous ∧ column.val = previous.val + 1 := by
  cases join with
  | fupFan _ _ _ _ first => omega
  | fanNext _ previous _ step => exact ⟨previous, rfl, step⟩

theorem fanReset_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : after.source = .fanReset root live)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanReset root live ∨
      ∃ column : Fin root.fanWord.bits.length,
        before.source = .fanStation root column ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val + 1 = root.fanWord.bits.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨column, hsource, hcolumn⟩ := fanReset_join_station root live join
    exact Or.inr ⟨column, hsource, last, hcolumn⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fanStation_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (piece : after.source = .fanStation root column)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanStation root column ∨
      ∃ previous : Fin root.fanWord.bits.length,
        before.source = .fanStation root previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ := fanStation_join_previous root column positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual reset descends to the completed last FAN station. -/
theorem fanReset_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (live : root.fanFinalState = .done),
        final.source = .fanReset root live →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (column : Fin root.fanWord.bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root column ∧
          before.index.val + 1 = before.source.moves.length ∧
          column.val + 1 = root.fanWord.bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root live hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanReset_predecessor root live hpiece successor with same | previous
        · obtain ⟨a, ha, writer, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, writer, column, lt_trans hlt hp, hreg, hsource, hlast, hcolumn⟩
        · obtain ⟨column, hsource, hlast, hcolumn⟩ := previous
          exact ⟨parent, hpN, before, column, hp, hparent, hsource, hlast, hcolumn⟩

/-- Every strictly earlier FAN column has an actual completed ancestor. -/
theorem fanStation_earlier_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (column target : Fin root.fanWord.bits.length),
        final.source = .fanStation root column → target.val < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root column target hpiece htarget
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanStation_predecessor root column (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root column target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every FAN column of an actual reset is an actual completed station before it. -/
theorem fanReset_completed_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : final.source = .fanReset root live) (target : Fin root.fanWord.bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fanStation root target ∧
      before.index.val + 1 = before.source.moves.length := by
  obtain ⟨a, ha, before, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
    fanReset_last_station T _ terminal ht rfl final registered root live piece
  by_cases equal : target.val = column.val
  · have e : target = column := Fin.ext equal
    subst e
    exact ⟨a, ha, before, hlt, hreg, hsource, hlast⟩
  · obtain ⟨a', ha', before', hlt', hreg', hsource', hlast'⟩ :=
      fanStation_earlier_column T _ a ha rfl before hreg root column target hsource
        (by have := target.isLt; omega)
    exact ⟨a', ha', before', lt_trans hlt' hlt, hreg', hsource', hlast'⟩

end Actual

end Tile.Construction.Passes.Fan.OutReadStopCover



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

end

end Tile.Construction.Passes.Fup.Registration



end

-- source: Tile.Construction.Passes.Fan.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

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

theorem native_moves {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) :
    s.moves = (nativeSource s).map (fun m => (m.1,Dispatch.fanTile root.side m.2)) := by
  cases source <;> simp only [nativeSource,Dispatch.SourcePiece.moves,
    Dispatch.fanReset,resetNative,List.map_map,Function.comp_def] <;> rfl

theorem own_of_route (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (member : t ∈ Tile.Construction.Passes.Fan.StructuralRouteRoles.routeRoleFamily.stock) :
    t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ member

theorem segment_no_launch (p : Bool) (first : Bool) (j : Nat) (m : FMove)
    (member : m ∈ Tile.Construction.Passes.Fan.Route.segmentPiece p first j) :
    Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece,List.mem_append] at member
  rcases member with (lower | west) | fork
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_lowerPiece p first _ m lower
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces.noLaunch_westRoutePiece p _ m
      west
  · obtain rfl := List.mem_singleton.mp fork
    exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_middleForkTile p

theorem reset_native_owned (p : Bool) (length : Nat) (m : FMove)
    (member : m ∈ resetNative p length) : m.2 ∈
        Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  simp only [resetNative,List.mem_append] at member
  rcases member with (tail | fork) | segments
  · exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.tailPiece_mem p _ m
      tail)
  · obtain rfl := List.mem_singleton.mp fork
    exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p .tailFork)
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp segments
    exact own_of_route _ (Tile.Construction.Passes.Fan.StructuralRouteCoverage.segmentPiece_mem p _
        _ m member)

theorem reset_native_no_launch (p : Bool) (length : Nat) (m : FMove)
    (member : m ∈ resetNative p length) :
        Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  simp only [resetNative,List.mem_append] at member
  rcases member with (tail | fork) | segments
  · exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_tailPiece p _ m tail
  · obtain rfl := List.mem_singleton.mp fork
    exact Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_tailForkTile p
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp segments
    exact segment_no_launch p _ _ m member

/-- These are source projections, not a classification assumption on a raw birth. -/
theorem native_owned_no_launch {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) (m : FMove) (member : m ∈ nativeSource s) :
    m.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock ∧
        Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch m.2 := by
  cases source with
  | station column =>
      obtain ⟨n,stationMember,rfl⟩ := List.mem_map.mp member
      refine ⟨?_,?_⟩
      · rw [Tile.Construction.Passes.Fan.String.ownFamily,
          Tile.Construction.Family.Family.stock_union]
        apply Finset.mem_union_left
        exact (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff n.2).mpr
          ⟨root.fanParity,root.fanStateAt column.val,
            root.fanWord.bits[column.val],n.1,stationMember⟩
      · intro d p face
        rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry
          root.fanParity (root.fanStateAt column.val) root.fanWord.bits[column.val]
          n stationMember d (.bfLaunch p) face with privateFace | ⟨_,_,_,impossible⟩
        · exact privateFace trivial
        · cases impossible
  | reset live =>
      exact ⟨reset_native_owned _ _ m member,reset_native_no_launch _ _ m member⟩

theorem native_direction {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : ResetAncestor root s) (d : Direction 3) :
    s.frame.direction d = Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side) d := by
  cases source <;> change Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn d = _ <;>
    rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn root]

theorem render_injective (side : Fin 4) : Function.Injective (Dispatch.fanTile side) := by
  intro a b equal
  exact GlueLift.liftTile_injective (Tile.Construction.Passes.Fan.String.labelName side)
    (Tile.Construction.Passes.Fan.SpellInj.labelName_injective side)
        (Tile.Construction.Frames.Frozen.tile_injective _ equal)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem steps_of_route (base : Finset (Position 3)) (route : List FMove)
    (checked : RouteOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      base route) : NativeSteps base route := by
  induction route generalizing base with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨out,step⟩,tail⟩ := checked
      exact ⟨⟨base,out,step,Finset.Subset.refl base⟩,ih _ tail⟩

theorem steps_mono {base larger : Finset (Position 3)} {route : List FMove}
    (checked : NativeSteps base route) (inclusion : base ⊆ larger) : NativeSteps larger route := by
  induction route generalizing base larger with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨past,out,step,origin⟩,tail⟩ := checked
      refine ⟨⟨past,out,step,origin.trans inclusion⟩,ih tail ?_⟩
      exact Finset.insert_subset_insert _ inclusion

theorem occupied_after (base : Finset (Position 3)) (route : List FMove) :
    occupiedAfter base route = base ∪ (route.map Prod.fst).toFinset := by
  induction route generalizing base with
  | nil => simp [occupiedAfter]
  | cons current rest ih =>
    change occupiedAfter (insert current.1 base) rest = _
    rw [ih]
    ext q
    simp only [List.map_cons,List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
    tauto

theorem steps_splice (base : Finset (Position 3)) (first : List FMove)
    (join : FMove) (rest : List FMove)
    (left : NativeSteps base (first ++ [join]))
    (right : NativeSteps (occupiedAfter base first) (join :: rest)) :
    NativeSteps base (first ++ join :: rest) := by
  induction first generalizing base with
  | nil => exact right
  | cons current first ih =>
    cases first with
    | nil => exact ⟨left.1,right⟩
    | cons next first =>
      exact ⟨left.1,ih (insert current.1 base) left.2 right⟩

theorem steps_translate {base : Finset (Position 3)} {route : List FMove}
    (checked : NativeSteps base route) (v : Position 3) :
    NativeSteps (base.image (Position.translate v)) (route.map (translateMove v)) := by
  induction route generalizing base with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨past,out,step,origin⟩,tail⟩ := checked
      refine ⟨⟨past.image (Position.translate v),out,step.translate v,?_⟩,?_⟩
      · exact Finset.image_mono _ origin
      · simpa only [List.map_cons,Finset.image_insert,translateMove] using ih tail

/-- A symbolic source ordinal extracts its original reference step and
only original blockers or cells through the current ordinal. -/
theorem steps_get (base : Finset (Position 3)) :
    ∀ (route : List FMove) (i : Nat) (checked : NativeSteps base route)
      (bound : i+1 < route.length),
      ∃ past out, LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet) past
        ⟨route[i]'(by omega),out,route[i+1]'bound⟩ ∧
        ∀ q ∈ past, q ∈ base ∨ q ∈ (route.take i).map Prod.fst := by
  intro route
  induction route generalizing base with
  | nil => intro i checked bound; simp at bound
  | cons current rest ih =>
    intro i checked bound
    cases rest with
    | nil => simp only [List.length_cons,List.length_nil] at bound; omega
    | cons next rest =>
      cases i with
      | zero =>
        obtain ⟨past,out,step,origin⟩ := checked.1
        exact ⟨past,out,step,fun q member => Or.inl (origin member)⟩
      | succ i =>
        obtain ⟨past,out,step,origin⟩ := ih (base := insert current.1 base)
          i checked.2 (by simp only [List.length_cons] at bound ⊢; omega)
        refine ⟨past,out,step,?_⟩
        intro q member
        rcases origin q member with initial | prior
        · rcases Finset.mem_insert.mp initial with equal | initial
          · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
          · exact Or.inl initial
        · exact Or.inr (List.mem_cons_of_mem _ prior)

theorem guide_in_base {length c : Nat} (bound : c < length) :
    pos (32*(c : Int)+31) 8 6 ∈ resetBase length := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr bound,by simp⟩

theorem fork_in_base {length c : Nat} (bound : c < length) :
    pos (32*(c : Int)+31) 1 0 ∈ resetBase length := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr bound,by simp⟩

theorem steps_prepend (base : Finset (Position 3)) (current next : FMove)
    (rest : List FMove) (head : rest.head? = some next)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩) (origin : past ⊆ base)
    (tail : NativeSteps (insert current.1 base) rest) :
    NativeSteps base (current :: rest) := by
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp head
  exact ⟨⟨past,out,step,origin⟩,tail⟩

attribute [local irreducible] NativeSteps RouteOK
  Tile.Construction.Passes.Fan.Route.lowerPoints Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute
  Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat

theorem lower_first_two :
    ∃ rest, Tile.Construction.Passes.Fan.Route.lowerPoints true 31 =
      ((31,8,4) : Tile.Construction.Passes.Fan.StructuralGuide.Pt) :: (31,9,4) :: rest := by
  obtain ⟨rest,spelling⟩ := List.head?_eq_some_iff.mp
      Tile.Construction.Passes.Fan.LowerPolyline.lower_flatMap_head
  rw [Tile.Construction.Passes.Fan.LowerPolyline.lowerPoints_eq_segments,spelling]
  exact ⟨rest,rfl⟩

theorem serial_first_face (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (i : Fin xs.length) (zero : i.val = 0) (rest : List
        Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (spelling : xs = (31,8,4) :: (31,9,4) :: rest)
    (incoming : Tile.Construction.Passes.Fan.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Fan.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) (d : Direction 3) :
    Tile.Construction.Passes.Fan.Route.serialTile xs (31,8,5) incoming edge finalPort i d =
      if d = zp then some incoming else if d = yp then some (edge 0) else none := by
  subst xs
  have index : i = ⟨0,by simp⟩ := Fin.ext zero
  subst i
  simp [Tile.Construction.Passes.Fan.Route.serialTile,Tile.Construction.Passes.Fan.Route.point,
      Tile.Construction.Passes.Fan.Route.prior,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,zp,yp] <;> rfl

theorem first_lower_step (p : Bool) :
    LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      {pos 31 8 5}
      ⟨Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0,yp,
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p⟩ := by
  have step := Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerFirst_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p
  rw [Tile.Construction.Passes.Fan.Links.lowerMoveNat_zero]
  refine ⟨step.1,?_,step.2.2.1,?_⟩
  · change pos 31 9 4 ∉ ({pos 31 8 5} : Finset (Position 3))
    decide
  · intro d different
    by_cases input : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ ({pos 31 8 5} : Finset (Position 3))
      decide
    · right
      rw [indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      obtain ⟨rest,spelling⟩ := lower_first_two
      rw [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile]
      change Tile.Construction.Passes.Fan.Route.serialTile
          (Tile.Construction.Passes.Fan.Route.lowerPoints true 31)
        (31,8,5) (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
        (some (xm,.west p .entrance)) Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex
            d = none
      rw [serial_first_face _ _ rfl rest spelling _ _ _ d,if_neg input,if_neg different]

theorem lower_occupied_one (p : Bool)
    (more : 1 < (Tile.Construction.Passes.Fan.Route.lowerPoints true 31).length) :
    Tile.Construction.Passes.Fan.LowerPolyline.lowerOccupied ⟨1,more⟩ =
      insert (Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0).1 {pos 31 8 5} := by
  obtain ⟨xs,spelling⟩ := lower_first_two
  have current : Tile.Construction.Passes.Fan.LowerPolyline.lowerPositionNat 0 = pos 31 8 4 := by
    rw [Tile.Construction.Passes.Fan.LowerPolyline.lowerPositionNat,dif_pos (by omega)]
    unfold Tile.Construction.Passes.Fan.LowerPolyline.lowerPosition
        Tile.Construction.Passes.Fan.Route.point
    simp only [spelling,List.getElem_cons_zero]
  rw [Tile.Construction.Passes.Fan.Links.lowerMoveNat_zero]
  simp only [Tile.Construction.Passes.Fan.LowerPolyline.lowerOccupied,Finset.range_one,
    Finset.image_singleton,current]
  ext q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem segment_steps_one (p : Bool) (first : Bool) :
    NativeSteps {pos 31 8 5} (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1) := by
  cases first
  · rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route]
    have h := steps_of_route _ _
      (Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute_ok
          Tile.Construction.Passes.Fan.Links.refS
        Tile.Construction.Passes.Fan.Links.refS_stock Tile.Construction.Passes.Fan.Links.refS_pos p)
    simpa only [Tile.Construction.Passes.Fan.MiddlePolyline.middleOccupied,Finset.range_zero,
      Finset.image_empty,Finset.insert_empty] using h
  · rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail]
    have route := Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute_ok
        Tile.Construction.Passes.Fan.Links.refS
      Tile.Construction.Passes.Fan.Links.refS_stock Tile.Construction.Passes.Fan.Links.refS_pos p
    obtain ⟨rest,first⟩ := Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_first p
    have spelling : Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p =
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p ::
          (rest ++ [Tile.Construction.Passes.Fan.WestForkJoint.middleMove p]) := by
      have h := (Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_exit p).symm
      rw [first,List.cons_append] at h
      exact h
    have head : (Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p).head? =
        some (Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p) :=
      (congrArg List.head? spelling).trans rfl
    apply steps_prepend _ _ _ _ head _ yp (first_lower_step p) (Finset.Subset.refl _)
    apply steps_mono (steps_of_route _ _ route)
    exact Finset.subset_of_eq (lower_occupied_one p _)

theorem segment_steps (p : Bool) (first : Bool) (j : Nat) :
    NativeSteps {pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5}
      (Tile.Construction.Passes.Fan.Route.segmentPiece p first j) := by
  have h := steps_translate (segment_steps_one p first)
    (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
  rw [← Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift] at h
  have equal : Position.translate (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
      (pos 31 8 5) = pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5 := by
    funext axis
    fin_cases axis <;> simp [Position.translate,pos]
  simpa only [Finset.image_singleton,equal] using h

theorem segment_spelling (p : Bool) (first : Bool) (j : Nat) :
    Tile.Construction.Passes.Fan.Route.segmentPiece p first j = segmentPre p first
                                                                j ++ [segmentFork p j] := rfl

theorem segment_west_prior (p : Bool) (first : Bool) (j : Nat) :
    pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5 ∈
      (segmentPre p first j).map Prod.fst := by
  rw [segmentPre,List.map_append,List.mem_append]
  right
  apply List.mem_map.mpr
  refine ⟨(pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5,
    Tile.Construction.Passes.Fan.Core.westTile p ⟨29,by decide⟩),?_,rfl⟩
  apply List.mem_map.mpr
  refine ⟨⟨29,by decide⟩,List.mem_finRange _,?_⟩
  apply Prod.ext
  · funext axis
    fin_cases axis <;> simp [pos] <;> omega
  · rfl

theorem segment_head (p : Bool) (j : Nat) :
    (Tile.Construction.Passes.Fan.Route.segmentPiece p false j).head? =
      some (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 0 0)
        (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)) := by
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift,List.head?_map,
    Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route,
    Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first]
  rfl

theorem boundary_lower {length j : Nat} (positive : 1 < j) (bound : j ≤ length)
    (p : Bool) (first : Bool) (base : Finset (Position 3))
    (initial : resetBase length ⊆ base) :
    NativeSteps (occupiedAfter base (segmentPre p first j))
      [segmentFork p j,nextLower p j] := by
  let shift := pos (Tile.Construction.Passes.Fan.Route.routeColumn j-63) 0 0
  have step := (Tile.Construction.Passes.Fan.MiddleForkLowerStep.middleFork_lower_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p).translate shift
  have current : translateMove shift (pos 31 8 5,Tile.Construction.Passes.Fan.Route.middleForkTile
      p) =
      segmentFork p j := by
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [shift,translateMove,segmentFork,Position.translate,pos] <;> omega
    · rfl
  rw [current] at step
  simp only [NativeSteps]
  refine ⟨⟨_,zm,step,?_⟩,trivial⟩
  intro q member
  rw [occupied_after]
  obtain ⟨old,oldMember,rfl⟩ := Finset.mem_image.mp member
  simp only [Tile.Construction.Passes.Fan.MiddleForkLowerStep.middleForkBlockers,
    Finset.mem_insert,Finset.mem_singleton] at oldMember
  rcases oldMember with rfl | rfl
  · apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    have equal : Position.translate shift (pos 32 8 5) =
        pos (Tile.Construction.Passes.Fan.Route.routeColumn j-31) 8 5 := by
      funext axis
      fin_cases axis <;> simp [shift,Position.translate,pos] <;> omega
    rw [equal]
    exact segment_west_prior p first j
  · apply Finset.mem_union_left
    apply initial
    have equal : Position.translate shift (pos 31 8 6) = pos (32*((j-2 : Nat) : Int)+31) 8 6 := by
      have cast : ((j-2 : Nat) : Int) = (j : Int)-2 := by omega
      funext axis
      fin_cases axis <;> simp [shift,Position.translate,pos,
                          Tile.Construction.Passes.Fan.Route.routeColumn,cast] <;> ring
    rw [equal]
    exact guide_in_base (by omega)

theorem boundary_head (p : Bool) (first : Bool) (base : Finset (Position 3))
    (stop : pos (-1) 8 4 ∈ base) :
    NativeSteps (occupiedAfter base (segmentPre p first 1))
      [segmentFork p 1,Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0] := by
  have step := Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep
    Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
        Tile.Construction.Passes.Fan.Links.refS_pos p
  simp only [NativeSteps]
  refine ⟨⟨_,zp,step,?_⟩,trivial⟩
  intro q member
  rw [occupied_after]
  simp only [Tile.Construction.Passes.Fan.MiddleForkStep.middleOccupied,Finset.mem_insert,
    Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (segment_west_prior p first 1)
  · exact Finset.mem_union_left _ stop

theorem segment_with_lower {length j : Nat} (positive : 1 < j) (bound : j ≤ length)
    (p : Bool) (first : Bool) (base : Finset (Position 3))
    (initial : resetBase length ⊆ base)
    (entry : pos (Tile.Construction.Passes.Fan.Route.routeColumn j) 8 5 ∈ base) :
    NativeSteps base (Tile.Construction.Passes.Fan.Route.segmentPiece p first
        j ++ [nextLower p j]) := by
  rw [segment_spelling,List.append_assoc]
  apply steps_splice
  · rw [← segment_spelling]
    exact steps_mono (segment_steps p first j) (Finset.singleton_subset_iff.mpr entry)
  · exact boundary_lower positive bound p first base initial

theorem segment_with_head (p : Bool) (first : Bool) (base : Finset (Position 3))
    (stop : pos (-1) 8 4 ∈ base) (entry : pos 31 8 5 ∈ base) :
    NativeSteps base (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1 ++
      [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  rw [segment_spelling,List.append_assoc]
  apply steps_splice
  · rw [← segment_spelling]
    exact steps_mono (segment_steps p first 1) (Finset.singleton_subset_iff.mpr entry)
  · exact boundary_head p first base stop

theorem segments_succ (p : Bool) (length count : Nat) :
    resetSegments p length (count+1) =
      Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (count+1 = length)) (count+1) ++
        resetSegments p length count := by
  rw [resetSegments,Tile.Construction.Passes.Fan.Links.range_succ_reverse,List.flatMap_cons]
  rfl

theorem segment_nonempty (p : Bool) (first : Bool) (j : Nat) :
    Tile.Construction.Passes.Fan.Route.segmentPiece p first j ≠ [] := by
  rw [segment_spelling]
  intro empty
  have length := congrArg List.length empty
  simp only [List.length_append,List.length_singleton,List.length_nil] at length
  omega

theorem segments_head (p : Bool) (length count : Nat) (positive : 0 < count)
    (strict : count < length) :
    (resetSegments p length count).head? =
      some (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn count-31) 0 0)
        (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : count ≠ 0)
  rw [segments_succ,List.head?_append_of_ne_nil _ (segment_nonempty _ _ _)]
  have decideFalse : decide (k+1 = length) = false := by simp; omega
  rw [decideFalse,segment_head]

theorem segments_steps (p : Bool) (length : Nat) :
    ∀ count, 0 < count → count ≤ length →
      ∀ base : Finset (Position 3), resetBase length ⊆ base →
      pos (Tile.Construction.Passes.Fan.Route.routeColumn count) 8 5 ∈ base →
      NativeSteps base (resetSegments p length count ++
        [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  intro count
  induction count with
  | zero => intro positive; omega
  | succ count ih =>
    intro positive bound base initial entry
    rw [segments_succ]
    cases count with
    | zero =>
      simpa only [resetSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.append_nil] using segment_with_head p (decide (1 = length)) base
          (initial (Finset.mem_insert_self _ _)) entry
    | succ count =>
      let segment := Tile.Construction.Passes.Fan.Route.segmentPiece p
        (decide (count+2 = length)) (count+2)
      let remaining := resetSegments p length (count+1)
      have head := segments_head p length (count+1) (by omega) (by omega)
      have same : translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn (count+1)-31) 0
          0)
          (Tile.Construction.Passes.Fan.MiddleForkLowerStep.nextMiddleFirst p) =
              nextLower p (count+2) := by
        congr 1
        funext axis
        fin_cases axis <;> simp [nextLower,Tile.Construction.Passes.Fan.Route.routeColumn,
                            pos] <;> ring
      rw [same] at head
      obtain ⟨rest,spell⟩ := List.head?_eq_some_iff.mp head
      have second := ih (by omega) (by omega) (occupiedAfter base segment) ?_ ?_
      · rw [spell,List.cons_append] at second
        rw [List.append_assoc,spell,List.cons_append]
        exact steps_splice base segment (nextLower p (count+2))
          (rest ++ [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0])
          (segment_with_lower (by omega) bound p _ base initial entry) second
      · rw [occupied_after]
        exact initial.trans Finset.subset_union_left
      · rw [occupied_after]
        apply Finset.mem_union_right
        apply List.mem_toFinset.mpr
        dsimp only [segment]
        rw [segment_spelling,List.map_append,List.mem_append]
        right
        have equal : (segmentFork p (count+2)).1 =
            pos (Tile.Construction.Passes.Fan.Route.routeColumn (count+1)) 8 5 := by
          funext axis
          fin_cases axis <;> simp [segmentFork,Tile.Construction.Passes.Fan.Route.routeColumn,
                              pos] <;> ring
        simpa only [List.map_singleton,List.mem_singleton,equal]

/-- Complete source reset with one actual emitted head sentinel. Width
and all repeated segment ordinals remain symbolic. -/
theorem reset_steps (p : Bool) (length : Nat) (positive : 0 < length) :
    NativeSteps (resetBase length) (resetNative p length ++
      [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0]) := by
  let shift := pos (32*((length-1 : Nat) : Int)) 0 0
  let tail := Tile.Construction.Passes.Fan.Route.tailPiece p (32*((length-1 : Nat) : Int)+31) ++
    [(pos (32*((length-1 : Nat) : Int)+31) 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)]
  let first :=
              translateMove shift
              (pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
    (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))
  have tailRoute := RouteOK.translate _ _
    (Tile.Construction.Passes.Fan.ReleaseTailFork.tailPiece_fork_lower_route
      Tile.Construction.Passes.Fan.Links.refS Tile.Construction.Passes.Fan.Links.refS_stock
          Tile.Construction.Passes.Fan.Links.refS_pos p) shift
  have tailSpell :
      ((Tile.Construction.Passes.Fan.Route.tailPiece p 31 ++
        [(pos 31 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile p)]) ++
        [(pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))]).map
          (translateMove shift) = tail ++ [first] := by
    rw [List.map_append,← Tile.Construction.Passes.Fan.Links.reset_tail_eq]
    rfl
  simp only [List.append_assoc,List.singleton_append] at tailSpell
  rw [tailSpell] at tailRoute
  have tailSteps : NativeSteps (resetBase length) (tail ++ [first]) := by
    apply steps_mono (steps_of_route _ _ tailRoute)
    intro q member
    obtain ⟨old,oldMember,rfl⟩ := Finset.mem_image.mp member
    have alternatives : old = pos 31 8 6 ∨ old = pos 31 1 0 := by simpa using oldMember
    have cast : ((length-1 : Nat) : Int) = (length : Int)-1 := by omega
    rcases alternatives with rfl | rfl
    · have equal : Position.translate shift (pos 31 8 6) =
          pos (32*((length-1 : Nat) : Int)+31) 8 6 := by
        funext axis
        fin_cases axis <;> simp [shift,Position.translate,pos]
      rw [equal]
      exact guide_in_base (by omega)
    · have equal : Position.translate shift (pos 31 1 0) =
          pos (32*((length-1 : Nat) : Int)+31) 1 0 := by
        funext axis
        fin_cases axis <;> simp [shift,Position.translate,pos]
      rw [equal]
      exact fork_in_base (by omega)
  have rest := segments_steps p length length positive le_rfl
    (occupiedAfter (resetBase length) tail)
    (by rw [occupied_after]; exact Finset.subset_union_left) ?_
  · have head : (resetSegments p length length).head? = some first := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : length ≠ 0)
      rw [segments_succ,List.head?_append_of_ne_nil _ (segment_nonempty _ _ _)]
      rw [decide_eq_true rfl,Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift,
        List.head?_map]
      obtain ⟨t,head,_,tile⟩ := Tile.Construction.Passes.Fan.Links.segment_one_head p true
      rw [head,tile rfl]
      simp only [Option.map_some]
      apply congrArg some
      dsimp only [first]
      apply congrArg (fun v => translateMove v
        (pos 31 8 4,Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)))
      have cast : ((n+1-1 : Nat) : Int) = (n : Int) := by omega
      simp only [shift,first,cast,Tile.Construction.Passes.Fan.Route.routeColumn,Nat.cast_add,
          Nat.cast_one]
      funext axis
      fin_cases axis <;> simp [pos] <;> ring
    obtain ⟨remaining,spell⟩ := List.head?_eq_some_iff.mp head
    rw [spell,List.cons_append] at rest
    change NativeSteps _ ((tail ++ resetSegments p length length) ++ _)
    rw [List.append_assoc,spell,List.cons_append]
    exact steps_splice _ tail first _ tailSteps rest
  · rw [occupied_after]
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    change _ ∈ (Tile.Construction.Passes.Fan.Route.tailPiece p _ ++ [_]).map Prod.fst
    rw [List.map_append,List.mem_append]
    right
    simp only [List.map_singleton,List.mem_singleton]
    funext axis
    have cast : ((length-1 : Nat) : Int) = (length : Int)-1 := by omega
    fin_cases axis <;> simp [Tile.Construction.Passes.Fan.Route.routeColumn,pos,cast] <;> ring

theorem segments_last (p : Bool) (length : Nat) :
    ∀ count, 0 < count → (resetSegments p length count).getLast? =
      some (pos (-1) 8 5,Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  intro count
  induction count with
  | zero => intro positive; omega
  | succ count ih =>
    intro positive
    rw [segments_succ,List.getLast?_append]
    cases count with
    | zero =>
      simp only [resetSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.getLast?_nil,Option.none_or]
      exact Tile.Construction.Passes.Fan.Links.segment_one_last p _
    | succ count => rw [ih (by omega)]; rfl

theorem reset_last (p : Bool) (length : Nat) (positive : 0 < length) :
    (resetNative p length).getLast? = some (pos (-1) 8 5,
        Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  change ((_ ++ _) ++ resetSegments p length length).getLast? = _
  rw [List.getLast?_append,segments_last p length length positive]
  rfl

theorem get_last_of (xs : List FMove) (last : FMove)
    (endpoint : xs.getLast? = some last) (i : Nat) (bound : i < xs.length)
    (terminal : i+1 = xs.length) : xs[i] = last := by
  rw [List.getLast?_eq_getElem?,show xs.length-1 = i by omega,
    List.getElem?_eq_getElem bound,Option.some.injEq] at endpoint
  exact endpoint

theorem reset_moves (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanReset root live).moves =
      (resetNative root.fanParity root.fanWord.bits.length).map
        (fun m => (m.1,Dispatch.fanTile root.side m.2)) := by
  simp only [Dispatch.SourcePiece.moves, Dispatch.fanReset, resetNative]

theorem reset_move (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) :
    r.localMove =
      let native := resetNative root.fanParity root.fanWord.bits.length
      let current := native[r.index.val]'(by
        have bound := r.index.isLt
        simpa only [source,reset_moves,List.length_map] using bound)
      (current.1,Dispatch.fanTile root.side current.2) := by
  change r.source.moves[r.index.val] = _
  simp only [source,Dispatch.SourcePiece.moves,Dispatch.fanReset,List.getElem_map]
  rfl

/-- Actual source-index successor, including the reset-to-head join.
The target uses the emitted head row, not an appended reference LU. -/
theorem head_moves_length (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanHead root live).moves.length =
      (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
  simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.length_map,List.length_finRange]

theorem sentinel_get (xs : List FMove) (last : FMove) (i : Nat)
    (terminal : i+1 = xs.length) (bound : i+1 < (xs ++ [last]).length) :
    (xs ++ [last])[i+1]'bound = last := by
  rw [List.getElem_append_right (by omega)]
  have zero : i+1-xs.length = 0 := by omega
  simp only [zero,List.getElem_cons_zero]

attribute [local irreducible] resetNative nativeSource

theorem reset_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) (ref : EntryRef) :
    let native := resetNative root.fanParity root.fanWord.bits.length
    let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove =
        let next := (native ++ [head])[r.index.val+1]'(by
          have bound := r.index.isLt
          simp only [source,reset_moves,List.length_map] at bound
          simp only [List.length_append,List.length_singleton]
          exact Nat.add_lt_add_right bound 1)
        (next.1,Dispatch.fanTile root.side next.2) := by
  dsimp only
  let native := resetNative root.fanParity root.fanWord.bits.length
  let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
  have bound : r.index.val < native.length := by
    simpa only [source,reset_moves,List.length_map] using r.index.isLt
  have fullBound : r.index.val+1 < (native ++ [head]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have choiceNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached r.index.val = false := by
      generalize indexEq : r.index.val = i
      rw [source]
      rfl
    rw [zero] at h
    cases chosen : r.choice with
    | none => rfl
    | some ref => rw [chosen] at h; cases h
  by_cases more : r.index.val+1 < r.source.moves.length
  · let after : Dispatch.Occurrence := ⟨ref,r.ref,r.source,⟨r.index.val+1,more⟩,none,
        by simp only [Option.isSome_none,source,Dispatch.SourcePiece.choiceReached]⟩
    refine ⟨after,Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,rfl,rfl,rfl,?_,?_⟩
    · unfold Dispatch.ChoiceStep
      rw [choiceNone]
      exact Or.inl rfl
    · change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl
    · have nextBound : r.index.val+1 < native.length := by
        simpa only [source,reset_moves,List.length_map] using more
      rw [List.getElem_append_left nextBound]
      show r.source.moves[r.index.val+1] = _
      have moves : r.source.moves = native.map (fun m => (m.1,Dispatch.fanTile root.side m.2)) :=
        source ▸ reset_moves root live
      simp only [moves,List.getElem_map]
  · have last : r.index.val+1 = r.source.moves.length := by have := r.index.isLt; omega
    let piece := Dispatch.SourcePiece.fanHead root live
    have headBound : 0 < piece.moves.length := by
      rw [head_moves_length]
      exact Tile.Construction.Passes.Fan.ReleaseForkBranch.headFirstIndex.isLt
    let after : Dispatch.Occurrence := ⟨ref,r.ref,piece,⟨0,headBound⟩,none,rfl⟩
    refine ⟨after,Dispatch.SourceGraph.join r after
      (source ▸ Dispatch.PieceJoin.fanHead root live) last rfl ?_,rfl,rfl,rfl,?_,?_,?_⟩
    · unfold Dispatch.JoinChoice
      rw [source]
    · change root.fanFrame = r.source.frame
      rw [source]
      rfl
    · have terminal : r.index.val+1 = native.length := by
        simpa only [source,reset_moves,List.length_map] using last
      have move := get_last_of native _
        (reset_last root.fanParity root.fanWord.bits.length
            (Tile.Construction.Passes.Fan.Links.fanWord_length_pos root))
        r.index.val bound terminal
      have oldMove := reset_move root live r source
      change r.localMove = ((native[r.index.val]'bound).1,
        Dispatch.fanTile root.side (native[r.index.val]'bound).2) at oldMove
      rw [move] at oldMove
      rw [oldMove]
      rfl
    · have terminal : r.index.val+1 = native.length := by
        simpa only [source,reset_moves,List.length_map] using last
      have exit := sentinel_get native head r.index.val terminal (by
        simp only [List.length_append,List.length_singleton]; omega)
      change after.localMove = (((native ++ [head])[r.index.val+1]'fullBound).1,
        Dispatch.fanTile root.side ((native ++ [head])[r.index.val+1]'fullBound).2)
      simp only [exit]
      change piece.moves[0] = _
      simp only [piece,Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,
        List.getElem_finRange,List.getElem_cons_zero]
      dsimp only [head]
      rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq _ 0
          Tile.Construction.Passes.Fan.ReleaseForkBranch.headFirstIndex.isLt]
      unfold Tile.Construction.Passes.Fan.HeadSegments.headMove
          Tile.Construction.Passes.Fan.HeadSegments.headPosition
        Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      rfl

theorem stop_mem_Blk (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanReset root live) :
    root.fanFrame.place (pos (-1) 8 4) ∈
      (AuthSource.dispatch r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.dispatch r : AuthSource code hcode hseed) =
      some (.dispatch root .fan) := by
    simp only [stage,source]
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.dispatch root .fan)).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.stop,root.fanFrame.place (pos (-1) 8 4)⟩,?_,rfl⟩
  simp [strip]

theorem station_cell_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live)
    (column : Fin root.fanWord.bits.length) (q : Position 3)
    (listed : q ∈ (Dispatch.SourcePiece.fanStation root column).moves.map
      (fun m => root.fanFrame.place m.1)) : q ≠ (history.placement c).position := by
  obtain ⟨b,hb,station,before,stationReg,stationSource,last⟩ :=
    Tile.Construction.Passes.Fan.OutReadStopCover.fanReset_completed_station T a ha r registered
        root live source column
  have stationListed : q ∈ station.source.moves.map (fun m => station.frame.place m.1) := by
    simpa only [Dispatch.Occurrence.frame,stationSource,Dispatch.SourcePiece.frame] using listed
  have allowed : FanWriter root station.source := by rw [stationSource]; rfl
  obtain ⟨d,hd,writer,writerRank,writerReg,writerSource,writerPosition⟩ :=
    Tile.Construction.Passes.Fan.OutgoingExitCapCover.completed_fan_writer T b hb station stationReg
        root
      allowed last q stationListed
  intro equal
  apply Tile.Construction.Select.ReturnRegistration.not_earlier_cell c d
    (lt_of_le_of_lt writerRank (lt_trans before earlier))
  have node := congrArg Prod.fst (T.1 d hd).node_eq
  rw [writerReg] at node
  exact node.symm.trans (writerPosition.trans equal)

theorem station_guide_listed (root : Dispatch.Root)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place (pos (32*(column.val : Int)+31) 8 6) ∈
      (Dispatch.SourcePiece.fanStation root column).moves.map
          (fun m => root.fanFrame.place m.1) := by
  rw [native_moves (ResetAncestor.station column)]
  simp only [nativeSource,List.map_map,Function.comp_def]
  rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl column.isLt]
  apply List.mem_map.mpr
  refine ⟨_,Tile.Construction.Passes.Fan.ReleaseGuideBlocker.guideBlocker_mem_station root.fanParity
    (root.fanStateAt column.val) (root.fanWord.bits[column.val]'column.isLt),?_⟩
  congr 1
  funext axis
  fin_cases axis <;> simp [translateMove,Position.translate,pos]

theorem station_fork_listed (root : Dispatch.Root)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place (pos (32*(column.val : Int)+31) 1 0) ∈
      (Dispatch.SourcePiece.fanStation root column).moves.map
          (fun m => root.fanFrame.place m.1) := by
  rw [native_moves (ResetAncestor.station column)]
  simp only [nativeSource,List.map_map,Function.comp_def]
  rw [Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl column.isLt]
  apply List.mem_map.mpr
  refine ⟨(pos 31 1 0,Tile.Construction.Passes.Fan.Station.forkTile root.fanParity
    (root.fanStateAt column.val) (root.fanWord.bits[column.val]'column.isLt)),?_,?_⟩
  · simp only [Tile.Construction.Passes.Fan.Station.stationPiece,List.mem_append,List.mem_singleton]
    exact Or.inr trivial
  · congr 1
    funext axis
    fin_cases axis <;> simp [translateMove,Position.translate,pos]

/-- Every fixed blocker has an actual already occupied source. The
original stop need is covered in the earlier Tower, using the checked
`fan_stop_cover` recipe; station blockers use actual earlier completions. -/
theorem base_not_birth (T : Tower raw N) (c a : history.NonseedOccurrence)
    (ha : history.rank a < N) (earlier : history.rank a < history.rank c)
    (r : Dispatch.Occurrence) (registered : (T.1 a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) (q : Position 3)
    (member : q ∈ resetBase root.fanWord.bits.length) :
    root.fanFrame.place q ≠ (history.placement c).position := by
  rcases Finset.mem_insert.mp member with rfl | stations
  · intro equal
    apply Tile.Construction.Passes.Fup.Registration.registered_fresh T a c ha earlier
    rw [registered,← equal]
    exact stop_mem_Blk root live r source
  · obtain ⟨column,bound,member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp stations)
    have bound := List.mem_range.mp bound
    let index : Fin root.fanWord.bits.length := ⟨column,bound⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact station_cell_not_birth T c a ha earlier r registered root live source index _
        (station_guide_listed root index)
    · exact station_cell_not_birth T c a ha earlier r registered root live source index _
        (station_fork_listed root index)

/-- All original reset ordinals, including its terminal head handoff,
produce the exact full next source node under the genuine raw binders. -/
theorem raw_fan_reset_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  have ancestor : ResetAncestor root r.source := source ▸ ResetAncestor.reset live
  obtain ⟨inputTile,inputOwned,inputTileEq,inputBlocked⟩ :=
    registered_input T _ a haN rfl r reg root ancestor
  let native := resetNative root.fanParity root.fanWord.bits.length
  let head := Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity 0
  let route := native ++ [head]
  have bound : r.index.val < native.length := by
    simpa only [source,reset_moves,List.length_map] using r.index.isLt
  have nextBound : r.index.val+1 < route.length := by
    simp only [route,List.length_append,List.length_singleton]
    omega
  have move := reset_move root live r source
  have nativeMember : native[r.index.val] ∈ nativeSource r.source := by
    simpa only [source,nativeSource] using List.getElem_mem bound
  obtain ⟨owned,noLaunch⟩ := native_owned_no_launch ancestor _ nativeMember
  have tileEq : inputTile = (native[r.index.val]'bound).2 :=
    render_injective root.side (inputTileEq.symm.trans (congrArg Prod.snd move))
  subst inputTile
  obtain ⟨past,out,step,origin⟩ := steps_get (code := code) (resetBase root.fanWord.bits.length)
    route r.index.val (reset_steps root.fanParity root.fanWord.bits.length
      (Tile.Construction.Passes.Fan.Links.fanWord_length_pos root)) nextBound
  rw [List.getElem_append_left bound] at step
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e :=
    Equiv.apply_symm_apply _ _
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input
      (native[r.index.val]'bound).2 := by
    intro equal
    apply fresh
    rw [position,← de,equal]
    exact inputBlocked
  have currentStock : Dispatch.fanTile root.side (native[r.index.val]'bound).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    have h := history.placement_mem a
    have node := congrArg Prod.snd (T.1 a haN).node_eq
    rw [reg] at node
    change r.tile = (history.placement a).tile at node
    rw [← node] at h
    change r.localMove.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
        at h
    rw [congrArg Prod.snd move] at h
    exact h
  have nativePositive := positive
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.localMove.2
    (history.placement c).tile e at nativePositive
  rw [congrArg Prod.snd move,← de] at nativePositive
  have classification := checked_contact root.side native[r.index.val] route[r.index.val+1]
    owned noLaunch currentStock past out step (history.placement c).tile d stock nativePositive
        notInput
  have frame : r.frame = root.fanFrame := congrArg Dispatch.SourcePiece.frame source
  have direction : r.frame.direction d = e :=
    (native_direction ancestor d).trans de
  have placed : (history.placement c).position =
      r.frame.place (nbr (native[r.index.val]'bound).1 d) := by
    have oldPosition := congrArg (fun m : StringMove => r.frame.place m.1) move
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [oldPosition,← direction]
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr _ _ _
  rcases classification with ⟨forward,childTile⟩ | blocked
  · obtain ⟨after,graph,href,hparent,hnone,afterFrame,predecessor,afterMove⟩ :=
      reset_target root live r source (.birth (history.rank c))
    have childPosition : (history.placement c).position = after.position := by
      rw [placed,forward,step.1]
      exact (congrArg (fun m : StringMove => r.frame.place m.1) afterMove).symm.trans
        (by change r.frame.place after.localMove.1 = after.frame.place after.localMove.1
            rw [afterFrame])
    have childTile' : (history.placement c).tile = after.tile :=
      childTile.trans (congrArg Prod.snd afterMove).symm
    have incoming : after.inputFace = e.opposite := by
      have reverse : nbr (route[r.index.val+1]'nextBound).1 out.opposite =
          (native[r.index.val]'bound).1 := by
        rw [← step.1,nbr_nbr_opposite]
      change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
      rw [afterFrame,afterMove,predecessor,move,
        Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
      have turn : r.frame.direction out.opposite =
          Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
              root.side) out.opposite :=
        native_direction ancestor out.opposite
      rw [turn,Tile.Construction.Family.OwnedFrame.turnJ_opp,← forward,de]
    have successor : Dispatch.SourceSuccessor r after := by
      refine ⟨graph,hparent,?_,?_,?_⟩
      · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
        rw [afterFrame,predecessor]
      · rw [incoming,← childPosition,position,nbr_nbr_opposite]
      · obtain ⟨label,parentFace,childFace⟩ :=
          Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
        refine ⟨label,?_,?_⟩
        · rw [incoming,← childTile']
          exact childFace
        · rw [incoming,Direction.opposite_opposite]
          exact parentFace
    exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile'⟩
  · rcases origin _ blocked with fixed | prior
    · apply False.elim
      apply base_not_birth T c a haN ha r reg root live source _ fixed
      rw [← frame]
      exact placed.symm
    · have prior' : nbr (native[r.index.val]'bound).1 d ∈
          (native.take r.index.val).map Prod.fst := by
        rw [List.take_append_of_le_length (by omega : r.index.val ≤ native.length)] at prior
        exact prior
      apply False.elim
      apply fresh
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      let index : Nat := r.index.val
      change _ ∈ (r.source.moves.take index).map (fun m => r.frame.place m.1)
      rw [native_moves ancestor,← List.map_take,List.map_map]
      obtain ⟨m,member,point⟩ := List.mem_map.mp prior'
      exact List.mem_map.mpr ⟨m,by simpa only [source,nativeSource] using member,
        (congrArg r.frame.place point).trans placed.symm⟩

/-- Whole original `fanReset` parent branch, without input, geometry,
receiver-classification, or future-readiness assumptions. -/
theorem raw_fan_reset_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_fan_reset_node T c hc a ha parent r registered root live source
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

end Tile.Construction.Passes.Fan.Registration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.Registration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanReset root live),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Fan.Registration.raw_fan_reset_admitted_proof
end
