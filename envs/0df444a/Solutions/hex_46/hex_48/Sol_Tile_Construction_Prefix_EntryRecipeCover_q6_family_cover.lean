-- Prove2me | solution 1 for Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:49:49.109284+00:00
-- url     : https://prove2.me/submissions/13b690fa-e402-4d61-8553-fba7994bcdb2

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_0d.hex_4c.Def_Tile_Construction_Seed_ResidueKeys
import Definitions.hex_b0.hex_c7.Def_Tile_Construction_Prefix_ReaderTableData
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.List.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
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
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Finset.SDiff
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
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
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.ExistsUnique
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Tactics
import Lean
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Seed.Columns
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

section Checks

variable {T : Templates} (hT : checksB T = true)

include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)

include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

end Separation

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

end Reach

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

include hT

variable {code : ℕ} (hE : exposedB T code = true)

include hE

end Exposed

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsFast
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

/-- All finite obligations of the eight templates, decided by the kernel (linear-pass form, `Tile.Construction.Seed.ColumnsFast`). -/
theorem templates_checks : checksB templates = true :=
  checksB_of_fast (W := bridgeWit) (by decide +kernel)

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

section MapChecks

variable (F : Entry → Entry)

variable {F}

theorem nodupB_map (hK : KeepsShape F) : ∀ l : List Entry, nodupB (l.map F) = nodupB l
  | [] => rfl
  | e :: rest => by
    simp only [List.map_cons, nodupB, List.all_map, Function.comp_def, sameCoord, hK.x, hK.y,
      hK.z, nodupB_map hK rest]

theorem adjB_map (hK : KeepsShape F) (l l' : List Entry) :
    adjB (l.map F) (l'.map F) = adjB l l' := by
  simp only [adjB, List.filter_map, List.all_map, Function.comp_def, hK.x, hK.y, hK.z]

theorem rootZ_map (hK : KeepsShape F) (T : Templates) :
    rootZ (fun b f l => (T b f l).map F) = rootZ T := by
  unfold rootZ
  dsimp only
  rw [List.find?_map]
  have hp : ((fun e : Entry => !e.route && e.pd == 6) ∘ F) = fun e => !e.route && e.pd == 6 := by
    funext e
    simp only [Function.comp_apply, hK.route, hK.pd]
  rw [hp]
  cases List.find? (fun e : Entry => !e.route && e.pd == 6) (T false true false) with
  | none => rfl
  | some e => exact hK.z e

theorem anchorB_map (hK : KeepsShape F) (T : Templates) (e : Entry) :
    anchorB (fun b f l => (T b f l).map F) (F e) = anchorB T e := by
  unfold anchorB
  rw [rootZ_map hK T, hK.route, hK.x, hK.y, hK.z]

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

theorem parentB_map (hK : KeepsShape F) (first : Bool) (pre : List Entry) (e : Entry)
    (hpre : ∀ e' ∈ pre, P e') (he : P e) (h : parentB T first pre e = true) :
    parentB (fun b f l => (T b f l).map F) first (pre.map F) (F e) = true := by
  unfold parentB at h ⊢
  rw [hK.pd, hK.prev]
  split_ifs at h ⊢
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [prevOK, allBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2 ⊢
    intro b hb f hf
    obtain ⟨e', he', hr, hl⟩ := h2 b hb f hf
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · rw [hK.pd]
      exact hL e e' he (hP b f false e' he') _ _ (Or.inr rfl) (Or.inr rfl) hl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨e', he', hr, hl⟩ := h
    refine ⟨F e', List.mem_map_of_mem he', ?_, ?_⟩
    · rw [hK.route, hK.route]
      exact hr
    · exact hL e e' he (hpre e' he') _ _ (Or.inl rfl) (Or.inr rfl) hl
  · rw [anchorB_map hK T e]
    exact h

theorem walkB_map (hK : KeepsShape F) (first : Bool) :
    ∀ pre l : List Entry, (∀ e ∈ pre, P e) → (∀ e ∈ l, P e) → walkB T first pre l = true →
      walkB (fun b f l => (T b f l).map F) first (pre.map F) (l.map F) = true
  | _, [], _, _, _ => rfl
  | pre, e :: rest, hpre, hl, h => by
    simp only [walkB, Bool.and_eq_true] at h
    simp only [List.map_cons, walkB, Bool.and_eq_true]
    refine ⟨parentB_map hP hL hK first pre e hpre (hl e List.mem_cons_self) h.1, ?_⟩
    have ih := walkB_map hK first (e :: pre) rest
      (fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hl _ List.mem_cons_self
        · exact hpre e' he')
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) h.2
    simpa only [List.map_cons] using ih

theorem bridgeB_map (hK : KeepsShape F) (l : List Entry) (hl : ∀ e ∈ l, P e)
    (h : bridgeB l = true) : bridgeB (l.map F) = true := by
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨eB, hB, hr, eA, hA, hr', k, hk, hlk⟩ := h
  refine ⟨F eB, List.mem_map_of_mem hB, by rw [hK.route]; exact hr, F eA,
    List.mem_map_of_mem hA, by rw [hK.route]; exact hr', k, hk, ?_⟩
  exact hL eB eA (hl _ hB) (hl _ hA) k 0 (Or.inl rfl) (Or.inl hr) hlk

/-- **The template checks carry over along a map that keeps the shape and the used links.** -/
theorem checksB_map (hK : KeepsShape F) (hT : checksB T = true) :
    checksB (fun b f l => (T b f l).map F) = true := by
  unfold checksB
  rw [Bool.and_eq_true]
  constructor
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun l => ?_
    have h := checks_template hT b f l
    unfold templateB at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [nodupB_map hK]
      exact h.1.1.1.1.1
    · exact walkB_map hP hL hK f [] (T b f l) (by simp) (hP b f l) h.1.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.1.2
    · simpa only [List.all_map, Function.comp_def, hK.x] using h.1.1.2
    · cases l
      · rfl
      · have hb : bridgeB (T b f true) = true := by simpa using h.1.2
        simpa using bridgeB_map hP hL hK (T b f true) (hP b f true) hb
    · simpa only [List.isEmpty_map] using h.2
  · refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr
      fun b' => (allBool_iff _).mpr fun l' => ?_
    dsimp only
    rw [adjB_map hK]
    exact checks_adj hT b f b' l'

end MapChecks

theorem headFix_keeps : KeepsShape headFix where
  x e := by unfold headFix; split_ifs <;> rfl
  y e := by unfold headFix; split_ifs <;> rfl
  z e := by unfold headFix; split_ifs <;> rfl
  route e := by unfold headFix; split_ifs <;> rfl
  pd e := by unfold headFix; split_ifs <;> rfl
  prev e := by unfold headFix; split_ifs <;> rfl

/-- `headFix` changes no face code but `zm` (index `4`). -/
theorem headFix_code (e : Entry) (j : ℕ) (hj : j ≠ 4) : (headFix e).code j = e.code j := by
  unfold headFix
  split_ifs
  · match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, h => exact absurd rfl h
    | n + 5, _ => rfl
  · rfl

/-- **Coordinate bounds of every branch-template entry.** -/
theorem branchTemplates_bounds : ∀ b f l : Bool, ∀ e ∈ branchTemplates b f l,
    -41 ≤ e.x ∧ e.x ≤ 32 ∧ -39 ≤ e.y ∧ e.y ≤ 25 ∧ -1 ≤ e.z ∧ e.z ≤ 18 ∧ e.z ≠ -14 ∧
      (e.x = -41 → e.y = -39 → e = headEntry) := by
  decide +kernel

/-- The links the checks use are kept by `headFix`. -/
theorem headFix_link (e e' : Entry) (he : ∃ b f l, e ∈ tdnTemplates b f l)
    (he' : ∃ b f l, e' ∈ tdnTemplates b f l) (k : ℕ) (s : ℤ) (hs : s = 0 ∨ s = 32)
    (hk : e.route = true ∨ k = e.pd) (h : linkB e e' k s = true) :
    linkB (headFix e) (headFix e') k s = true := by
  have hB : ∀ e, (∃ b f l, e ∈ tdnTemplates b f l) →
      -41 ≤ e.x ∧ (e.x = -41 → e.y = -39 → headFix e = headEntry) := by
    rintro e ⟨b, f, l, hm⟩
    have := branchTemplates_bounds b f l (headFix e) (List.mem_map_of_mem hm)
    rw [headFix_keeps.x, headFix_keeps.y] at this
    exact ⟨this.1, this.2.2.2.2.2.2.2⟩
  rw [linkB_iff] at h ⊢
  obtain ⟨hk6, hx, hy, hz, hc0, hc⟩ := h
  rw [headFix_keeps.x, headFix_keeps.x, headFix_keeps.y, headFix_keeps.y, headFix_keeps.z,
    headFix_keeps.z]
  -- the code of `e` across `k`
  have hck : (headFix e).code k = e.code k := by
    by_cases h4 : k = 4
    · subst h4
      by_cases hH : e.x = -41 ∧ e.y = -39
      · have hE := (hB e he).2 hH.1 hH.2
        have hpd : e.pd = 3 := by rw [← headFix_keeps.pd, hE] <;> rfl
        have hr : e.route = false := by rw [← headFix_keeps.route, hE] <;> rfl
        rcases hk with hk | hk
        · rw [hr] at hk; exact absurd hk (by decide)
        · omega
      · unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · exact headFix_code e k h4
  -- the code of `e'` across `opp k`
  have hck' : (headFix e').code (opp k) = e'.code (opp k) := by
    by_cases h5 : k = 5
    · subst h5
      by_cases hH : e'.x = -41 ∧ e'.y = -39
      · exfalso
        have hE' := (hB e' he').2 hH.1 hH.2
        have hz' : e'.z = 7 := by rw [← headFix_keeps.z, hE'] <;> rfl
        have d1 : dx 5 = 0 := rfl
        have d2 : dy 5 = 0 := rfl
        have d3 : dz 5 = 1 := rfl
        have hlo := (hB e he).1
        have hex : e.x = -41 := by rcases hs with rfl | rfl <;> omega
        have hE := (hB e he).2 hex (by omega)
        have hz7 : e.z = 7 := by rw [← headFix_keeps.z, hE] <;> rfl
        omega
      · show (headFix e').code 4 = e'.code 4
        unfold headFix
        rw [if_neg (fun h => hH ⟨h.1, h.2.1⟩)]
    · apply headFix_code
      intro h4
      apply h5
      interval_cases k <;> simp_all [opp]
  exact ⟨hk6, hx, hy, hz, by rw [hck]; exact hc0, by rw [hck, hck']; exact hc⟩

/-- The eight template checks hold for the branch-head templates: carried over from the
committed `Tile.Construction.Seed.ColumnsTdn.templates_checks` along `headFix`. -/
theorem branchTemplates_checks : checksB branchTemplates = true :=
  checksB_map (F := headFix) (T := tdnTemplates) (P := fun e => ∃ b f l, e ∈ tdnTemplates b f l)
    (fun b f l e he => ⟨b, f, l, he⟩) headFix_link headFix_keeps
        Tile.Construction.Seed.ColumnsTdn.templates_checks

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.Simulation.PlatformIndex
section

namespace Tile

namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

end PlatformTileIndex

end Simulation

end Tile



end

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- In a list whose images under `f` are pairwise distinct, searching for the
first element with a given image finds exactly the element that has it. -/
theorem find?_eq_of_mem_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ (l : List α) (a : α), a ∈ l → (l.map f).Nodup →
      l.find? (fun e => decide (f e = f a)) = some a := by
  intro l
  induction l with
  | nil => intro a hmem _; exact absurd hmem (by simp)
  | cons head tail ih =>
      intro a hmem hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      by_cases hhead : f head = f a
      · rw [List.find?_cons_of_pos (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · exact absurd (List.mem_map.mpr ⟨a, htail, hhead.symm⟩) hnodup.1
      · rw [List.find?_cons_of_neg (by simpa using hhead)]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact absurd rfl hhead
        · exact ih a htail hnodup.2

/-- Occupancy for a listed placement.  `decodeSeed` takes the *first* placement
whose position matches, so a listed placement is honoured exactly when no
earlier placement claims its cell.  Position `Nodup` is the usual way to supply
that, and it is what a seed manifest has to prove anyway. -/
theorem decodeSeed_eq_of_mem_of_nodup {program : ProgramData}
    {index : PlatformTileIndex platform} {entry : SeedPlacementCode}
    (hmem : entry ∈ program.seed)
    (hnodup : (program.seed.map fun e => e.position (d := d)).Nodup) :
    program.decodeSeed index (entry.position d) =
      some (index.decodeTileId entry.tileId) := by
  simp only [decodeSeed]
  rw [find?_eq_of_mem_of_nodup (fun e => e.position (d := d)) program.seed entry
    hmem hnodup]

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

/-- Every station of a row reads one symbol of the word at its own suffix. -/
theorem mem_stations (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : ∃ pre, w = pre ++ t.2.1 :: t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, hpre⟩ := ih (D.step s b) ht
        exact ⟨b :: pre, by rw [hpre]; rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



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

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Prefix.ReaderTableData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serTable

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.Q6serGen (QState qdelta qdone qpost qcls qcellOK readGuard nextReadGuard probeStore qorderOK qorderOK_all)

open Tile.Construction.Prefix.ReaderWord (qrun)

namespace Table

variable (T : Table)

end Table

theorem odd_localMoves : oddTable.localMoves = Tile.Construction.Prefix.PrefixReader.localMoves :=
    (rfl)

theorem odd_luTile : oddTable.luTile = Tile.Construction.Prefix.PrefixReader.luTile := rfl

theorem odd_exitGuard : Table.exitGuard = Tile.Construction.Prefix.PrefixReader.exitGuard := (rfl)

end

end Tile.Construction.Prefix.Q6serTable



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

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- Membership transport with the station element type fixed explicitly.
This avoids simplifying the dependent `Driver.State` projection. -/
theorem mem_offset_stations_iff (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool) :
    t ∈ (D.offset v).stations s w ↔ t ∈ D.stations s w := by
  exact Iff.of_eq (congrArg (fun xs : List (D.State × Bool × List Bool) => t ∈ xs)
    (offset_stations D v s w))

end Tile.Construction.Probe.RowTransport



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

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Prefix.ReaderChainMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderBackwriteProducer (backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowTransport (shiftPlacement mem_offset_stations_iff)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.RowsAllCuts (resetHeadGuard initialVacantReserve)

/-- Station `j` of the Q6SER row sits at column `C+1-j` of the chain frame. -/
theorem q_station_frame (C j : ℕ) (p : Position 3) :
    Position.translate (qFrame C) (Position.translate (q6serDriver.origin j) p) =
      cp ((C : ℤ) + 1 - j) (posCell p) := by
  funext i
  fin_cases i <;>
    simp [qFrame, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
        q6serDriver, cp,
      cellPos, addCell, col, posCell, pos] <;> ring

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

/-- Every unread length below the row length has its station. -/
theorem stations_exists (s : D.State) (w : List Bool) (j : ℕ) (hj : j < w.length) :
    ∃ t ∈ D.stations s w, t.2.2.length = j := by
  induction w generalizing s with
  | nil => simp at hj
  | cons b w ih =>
      by_cases h : j = w.length
      · exact ⟨(s, b, w), by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                              List.mem_cons_self, h.symm⟩
      · obtain ⟨t, ht, hl⟩ := ih (D.step s b) (by simp only [List.length_cons] at hj; omega)
        exact ⟨t, by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                        List.mem_cons_of_mem _ ht, hl⟩

end Stations

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Delivered

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

end Coverage

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Prefix.ReaderChainJoin

open Tile.Construction.Prefix.ReaderChainMaterial

open Tile.Construction.Passes.Declared

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Probe.RowTransport (offset_stations mem_offset_stations_iff)

section Table

variable {C M : ℕ} (I : DeliveredInput C M)

/-- Every station of the delivered word reads exactly the word's bit at its
own column, `I.word.length - 1 - t.2.2.length`. -/
theorem station_bit (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial I.word) :
    t.2.1 = bitAt I (I.word.length - 1 - t.2.2.length) := by
  obtain ⟨pre, hpre⟩ := q6serDriver.mem_stations qInitial I.word t ht
  have hlen : I.word.length = pre.length + 1 + t.2.2.length := by
    rw [hpre]; simp only [List.length_append, List.length_cons]; omega
  have hj : I.word.length - 1 - t.2.2.length = pre.length := by omega
  show t.2.1 = (I.word[I.word.length - 1 - t.2.2.length]?).getD false
  rw [hj, hpre, List.getElem?_append_right (le_refl pre.length), Nat.sub_self]
  rfl

/-- Every column `j < L` has an actual station reading its bit, at suffix
length `L - 1 - j`. -/
theorem station_of_col (j : ℕ) (hj : j < I.word.length) :
    ∃ t ∈ q6serDriver.stations qInitial I.word,
      t.2.2.length = I.word.length - 1 - j ∧ t.2.1 = bitAt I j := by
  obtain ⟨t, ht, hlen⟩ := stations_exists q6serDriver qInitial I.word
    (I.word.length - 1 - j) (by omega)
  refine ⟨t, ht, hlen, ?_⟩
  have hb := station_bit I t ht
  rwa [hlen, show I.word.length - 1 - (I.word.length - 1 - j) = j from by omega] at hb

/-- The lift of a local cell to the chain frame, at station suffix length
`r`, in the order `carried.image (translate (qFrame C)) |>.image (translate
(origin r))` that `cutOccupied` actually produces. -/
theorem lift_at (r : ℕ) (p : Position 3) :
    Position.translate (q6serDriver.origin r) (Position.translate (qFrame C) p) =
      cp ((C : ℤ) + 1 - r) (posCell p) := by
  rw [translate_comm]
  exact q_station_frame C r p

/-- **The occupied table, checked against the real cut.** `p` is required
occupied by the Q6SER `regionalCut` iff it is an input read blocker, a
nonfinal exit guard, the final cap, or the initial gate. -/
theorem mem_cutOccupied_parts (p : Position 3) :
    p ∈ (qDriver C).cutOccupied qInitial true I.tailBits ↔
      (∃ j < I.word.length, p = cp (j : ℤ) (posCell (readGuard (bitAt I j)))) ∨
      (∃ j < I.word.length - 1, p = cp (j : ℤ) (posCell (exitGuard false))) ∨
      p = finalCap C M I ∨
      p = initialGate := by
  have hL : I.word.length = C + 2 := I.full_length
  have htail : I.tailBits.length = C + 1 := by
    have h2 : I.word.length = I.tailBits.length + 1 := rfl
    omega
  have hcarried : ∀ t : q6serDriver.State × Bool × List Bool,
      q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty =
        ({readGuard t.2.1, exitGuard t.2.2.isEmpty} : Finset (Position 3)) := fun _ => rfl
  have hparent : q6serDriver.parent qInitial true I.tailBits.isEmpty =
      ({pos (-1) 1 0} : Finset (Position 3)) := rfl
  have hIw : I.word = true :: I.tailBits := rfl
  have hunfold : p ∈ (qDriver C).cutOccupied qInitial true I.tailBits ↔
      (∃ t ∈ q6serDriver.stations qInitial I.word,
        p ∈ ((q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty).image
          (Position.translate (qFrame C))).image
          (Position.translate (q6serDriver.origin t.2.2.length))) ∨
      p ∈ ((q6serDriver.parent qInitial true I.tailBits.isEmpty).image
        (Position.translate (qFrame C))).image
        (Position.translate (q6serDriver.origin I.tailBits.length)) := by
    unfold Tile.Construction.Passes.Driver.Driver.cutOccupied
    rw [Finset.mem_union, mem_listUnion, hIw]
    have hc : ∀ t : q6serDriver.State × Bool × List Bool,
        (qDriver C).carried t.1 t.2.1 t.2.2.isEmpty =
          (q6serDriver.carried t.1 t.2.1 t.2.2.isEmpty).image (Position.translate (qFrame C)) :=
      fun _ => rfl
    have hp0 : (qDriver C).parent qInitial true I.tailBits.isEmpty =
        (q6serDriver.parent qInitial true I.tailBits.isEmpty).image
            (Position.translate (qFrame C)) :=
      rfl
    constructor
    · rintro (⟨t, ht, hp⟩ | hp)
      · exact Or.inl ⟨t, (mem_offset_stations_iff q6serDriver (qFrame C) qInitial
          (true :: I.tailBits) t).mp ht, by
              rwa [hc t, Tile.Construction.Passes.Driver.Driver.offset_origin] at hp⟩
      · exact Or.inr (by rwa [hp0, Tile.Construction.Passes.Driver.Driver.offset_origin] at hp)
    · rintro (⟨t, ht, hp⟩ | hp)
      · exact Or.inl ⟨t, (mem_offset_stations_iff q6serDriver (qFrame C) qInitial
          (true :: I.tailBits) t).mpr ht, by
              rwa [hc t, Tile.Construction.Passes.Driver.Driver.offset_origin]⟩
      · exact Or.inr (by rwa [hp0, Tile.Construction.Passes.Driver.Driver.offset_origin])
  rw [hunfold]
  constructor
  · rintro (⟨t, ht, hp⟩ | hp)
    · rw [hcarried] at hp
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hp
      have hrlt : t.2.2.length < I.word.length := q6serDriver.stations_length_lt qInitial I.word t
          ht
      have hbit := station_bit I t ht
      rcases hp with hp | hp
      · left
        refine ⟨I.word.length - 1 - t.2.2.length, by omega, ?_⟩
        rw [hp, lift_at t.2.2.length, ← hbit]
        congr 1
        omega
      · by_cases hr0 : t.2.2.length = 0
        · right; right; left
          have hempty : t.2.2.isEmpty = true := by
            rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero hr0
          rw [hempty] at hp
          rw [hp, lift_at t.2.2.length]
          unfold finalCap
          congr 1
          omega
        · right; left
          have hnempty : t.2.2.isEmpty = false := by
            rw [← Bool.not_eq_true, List.isEmpty_iff]
            intro hcontra
            exact hr0 (by simpa using congrArg List.length hcontra)
          rw [hnempty] at hp
          refine ⟨I.word.length - 1 - t.2.2.length, by omega, ?_⟩
          rw [hp, lift_at t.2.2.length]
          congr 1
          omega
    · rw [hparent] at hp
      simp only [Finset.image_singleton, Finset.mem_singleton] at hp
      right; right; right
      show p = initialGate
      rw [hp, htail, lift_at (C + 1)]
      show cp ((C : ℤ) + 1 - ((C:ℕ) + 1)) (posCell (pos (-1) 1 0)) = initialGate
      have : ((C : ℤ) + 1 - ((C:ℕ) + 1)) = 0 := by ring
      rw [this]
      rfl
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl)
    · left
      obtain ⟨t, ht, hlen, hbit⟩ := station_of_col I j (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      left
      rw [lift_at t.2.2.length, hbit, hlen]
      congr 2
      omega
    · left
      obtain ⟨t, ht, hlen, -⟩ := station_of_col I j (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      right
      have hr0 : t.2.2.length ≠ 0 := by omega
      have hnempty : t.2.2.isEmpty = false := by
        rw [← Bool.not_eq_true, List.isEmpty_iff]
        intro hcontra
        exact hr0 (by simpa using congrArg List.length hcontra)
      rw [hnempty, lift_at t.2.2.length, hlen]
      congr 2
      omega
    · left
      obtain ⟨t, ht, hlen, -⟩ := station_of_col I (I.word.length - 1) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hcarried]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      right
      have hr0 : t.2.2.length = 0 := by omega
      have hempty : t.2.2.isEmpty = true := by
        rw [List.isEmpty_iff]; exact List.eq_nil_of_length_eq_zero hr0
      rw [hempty, lift_at t.2.2.length, hr0]
      unfold finalCap
      congr 1
      omega
    · right
      rw [hparent]
      simp only [Finset.image_singleton, Finset.mem_singleton]
      show initialGate = Position.translate (q6serDriver.origin I.tailBits.length)
        (Position.translate (qFrame C) (pos (-1) 1 0))
      rw [htail, lift_at (C + 1)]
      show initialGate = cp ((C:ℤ) + 1 - ((C:ℕ) + 1)) (posCell (pos (-1) 1 0))
      have : ((C : ℤ) + 1 - ((C:ℕ) + 1)) = 0 := by ring
      rw [this]
      rfl

/-- **§1.2 headline.** `entryOcc` equals the real Q6SER `regionalCut`'s
occupied need, plus the inherited `drpStop`. Checked directly against
`Driver.cutOccupied`; no mismatch was found in the table. -/
theorem entryOcc_eq :
    entryOcc C M I = (qDriver C).cutOccupied qInitial true I.tailBits ∪ {drpStop} := by
  ext p
  unfold entryOcc
  simp only [Finset.mem_union, Finset.mem_singleton, inputReadCells, nonfinalExitGuards,
    Finset.mem_image, Finset.mem_range, eq_comm (b := p)]
  rw [mem_cutOccupied_parts I p]
  simp only [or_assoc]

end Table

end

end Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin



end

-- source: Tile.Construction.Seed.MacroSeedLane
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedLane

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.Columns (Entry Templates seedManifest mem_seedManifest cellPos)

open Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.MacroSeedCensus (rho laneX laneY lanePath trunk seedRel)

open Tile.Construction.Seed.LaneVacant (resCol resEnd ResCell NeighbourResidue)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz vec)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

open Tile.Construction.Model.Scale (Pt)

theorem laneY_eq (n : ℕ) : laneY n = Tile.Construction.Model.Repr.halfScale n + 58 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have ha : (Tile.Construction.Model.Scale.radiusR5 n : ℤ) = 17 *
      Tile.Construction.Chain.RetentionHome.hz n + 57 := by
    have := (Tile.Construction.Model.Scale.scaleR5_closed_form n).1
    unfold Tile.Construction.Chain.RetentionHome.hz; omega
  unfold laneY; omega

theorem laneX_eq (n : ℕ) : laneX n = -(32 * Lz n) - 58 := by
  unfold laneX Lz; ring

theorem half_ge (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n :=
  Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

variable {SL : Type} [DecidableEq SL]

open Tile.Construction.Model.ServiceInstallLayout (slice Payload)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Witness (R5CodeData)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedLane



end

-- source: Tile.Construction.Seed.MacroSeedProgram
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Seed.MacroSeedDecode (placeR5 SeedCentreCensus)

open Tile.Construction.Seed.MacroSeedCensus (seedRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_bounds)

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Model.ServiceInstallLayout (slice)

theorem position_posCode (p : Position 3) (t : ℕ) :
    (⟨posCode p, t⟩ : SeedPlacementCode).position 3 = p := by
  funext i
  fin_cases i <;> rfl

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

end Tile.Construction.Seed.MacroSeedProgram



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest mem_seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin laneY_eq laneX_eq half_ge Lz_nonneg)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode position_posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates branchTemplates_checks branchTemplates_bounds headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2

theorem centreRel_eq : centreRel = pos 0 0 (-14) := by
  funext i; fin_cases i <;> rfl

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem rho_zero (p : Position 3) : rho 0 p = p := by
  funext i; fin_cases i <;> rfl

theorem rho_injective (k : Fin 4) : Function.Injective (rho k) := by
  intro p q h
  rw [rho_eq, rho_eq] at h
  exact (qt k).rotatePosition_injective h

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem placeR5_injective (n : ℕ) (y₀ : Position 2) : Function.Injective (placeR5 n y₀) := by
  intro p q h
  rw [placeR5_eq_translate, placeR5_eq_translate] at h
  exact add_left_cancel h

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

theorem move_zero_eq (n : ℕ) (y₀ : Position 2) (p : Position 3) :
    move .zero (vOff n y₀) p = placeR5 n y₀ p := by
  rw [show QuarterTurn.zero = qt 0 from rfl, move_eq, rho_zero]

theorem centreM_pos (mask : Fin 4 → Bool) :
    (centreM mask).map SeedCell.position = centreRel :: trunk := by
  simp only [centreM, List.map_cons, List.map_map]; rfl

theorem laneM_pos (n : ℕ) : (laneM n).map SeedCell.position = lanePath n := by
  simp only [laneM, lanePath, List.map_append, List.map_map]; rfl

theorem pieceM_pos (n : ℕ) (w : List Bool) :
    (pieceM n w).map SeedCell.position = lanePath n ++ resPos n w := by
  simp only [pieceM, List.map_append, laneM_pos]

theorem movedM_pos {α β : Type} [DecidableEq α] [DecidableEq β] (k : QuarterTurn)
    (v : Position 3) (f : α → β) (M : Manifest 3 α) :
    (movedM k v f M).map SeedCell.position = (M.map SeedCell.position).map (move k v) := by
  simp only [movedM, List.map_map]; rfl

theorem mem_lanePath {n : ℕ} {q : Position 3} (hq : q ∈ lanePath n) :
    (∃ j : ℕ, (j : ℤ) < laneY n ∧ q = pos 0 ((j : ℤ) + 1) (-32)) ∨
    (∃ j : ℕ, (j : ℤ) < -laneX n ∧ q = pos (-((j : ℤ) + 1)) (laneY n) (-32)) ∨
    (∃ j : ℕ, j < 38 ∧ q = pos (laneX n) (laneY n) (-31 + (j : ℤ))) := by
  unfold lanePath at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)

theorem res_coords {n : ℕ} {w : List Bool} {q : Position 3} (hq : q ∈ resPos n w) :
    ∃ i < w.length, ∃ e ∈ colTemplate branchTemplates w i,
      q 0 = -(32 * Lz n + 17) + (32 * (i : ℤ) + e.x) ∧
        q 1 = Tile.Construction.Model.Repr.halfScale n + 97 + e.y ∧ q 2 = e.z := by
  obtain ⟨cell, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  refine ⟨i, hi, e, he, ?_, ?_, ?_⟩ <;>
    simp [Tile.Construction.Seed.Columns.colCell, cellPos, resOrigin,
        Tile.Construction.Seed.Columns.pos, Tile.Construction.Seed.MacroSeedCensus.pos]

theorem laneY_pos (n : ℕ) : 58 ≤ laneY n := by
  have := half_ge n; have := Lz_nonneg n; rw [laneY_eq]; omega

theorem laneX_neg (n : ℕ) : laneX n ≤ -58 := by
  have := Lz_nonneg n; rw [laneX_eq]; omega

/-- **The side-`S` cells lie in the quadrant `x ≤ 0 < y`.** -/
theorem side0 (n : ℕ) {w : List Bool} (hlen : w.length =
    Tile.Construction.Model.Scale.wordLengthR5 n)
    {q : Position 3} (hq : q ∈ lanePath n ++ resPos n w) : q 0 ≤ 0 ∧ 1 ≤ q 1 := by
  have hY := laneY_pos n
  have hX := laneX_neg n
  rcases List.mem_append.mp hq with hq | hq
  · rcases mem_lanePath hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      simp [Tile.Construction.Seed.MacroSeedCensus.pos] <;> omega
  · obtain ⟨i, hi, e, he, h0, h1, -⟩ := res_coords hq
    have hb := branchTemplates_bounds _ _ _ e he
    have hLw : (w.length : ℤ) = Lz n := by rw [hlen]; rfl
    have hi' : (i : ℤ) + 1 ≤ Lz n := by omega
    have hw := half_ge n
    have hL := Lz_nonneg n
    rw [h0, h1]
    omega

theorem lanePath_nodup (n : ℕ) : (lanePath n).Nodup := by
  unfold lanePath
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).1; omega
  · rintro a ha b hb rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    have := (pos_inj h).1; omega
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rintro a ha b hb rfl
    obtain ⟨j, -, h⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha <;>
      have := (pos_inj h).2.2 <;> omega

/-- **The side-`S` positions are distinct**: lane segments, the residue columns, and the
riser against the residue (they meet in `(x, y)` only at the head, at `z = 7`). -/
theorem side_nodup (n : ℕ) (w : List Bool) :
    (lanePath n ++ resPos n w).Nodup := by
  rw [List.nodup_append]
  refine ⟨lanePath_nodup n,
    Tile.Construction.Seed.Columns.seedManifest_position_nodup branchTemplates_checks (resOrigin n)
        w, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨i, hi, e, he, h0, h1, h2⟩ := res_coords hb
  have hbd := branchTemplates_bounds _ _ _ e he
  rcases mem_lanePath ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h2; omega
  · simp [Tile.Construction.Seed.MacroSeedCensus.pos] at h0 h1 h2
    rw [laneX_eq] at h0
    rw [laneY_eq] at h1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hx : e.x = -41 := by push_cast at h0; omega
      have hy : e.y = -39 := by omega
      have hhe := hbd.2.2.2.2.2.2.2 hx hy
      subst hhe
      simp [headEntry] at h2
      omega
    · have hlo := Tile.Construction.Seed.Columns.colTemplate_lo branchTemplates_checks w
        (by omega : i ≠ 0) e he
      have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
      omega

theorem quad_rho (k : Fin 4) {q : Position 3} (h0 : q 0 ≤ 0) (h1 : 1 ≤ q 1) :
    Quad k (rho k q) := by
  fin_cases k <;> simp [Quad, rho] <;> omega

theorem quad_disj {k k' : Fin 4} (h : k ≠ k') {p : Position 3} (hk : Quad k p)
    (hk' : Quad k' p) : False := by
  fin_cases k <;> fin_cases k' <;> simp [Quad] at h hk hk' <;> omega

theorem quad_axis {k : Fin 4} {p : Position 3} (hk : Quad k p) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    False := by
  fin_cases k <;> simp [Quad] at hk <;> omega

theorem seedRelM_eq (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool) :
    seedRelM n words mask = trunk ++ sides n words mask := rfl

theorem mem_sides {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) {r : Position 3}
    (hr : r ∈ sides n words mask) : ∃ k, mask k = true ∧ Quad k r := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hr
  by_cases hm : mask k = true
  · rw [if_pos hm] at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h0, h1⟩ := side0 n (hlen k) hq
    exact ⟨k, hm, quad_rho k h0 h1⟩
  · rw [if_neg hm] at hk; simp at hk

theorem trunk_axis {r : Position 3} (hr : r ∈ trunk) : r 0 = 0 ∧ r 1 = 0 ∧ r 2 ≤ -15 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  simp [Tile.Construction.Seed.MacroSeedCensus.pos]

/-- **The signed-frame cells are distinct**, for every `n`, mask and words of length `L`. -/
theorem rel_nodup (n : ℕ) (words : Fin 4 → List Bool) (mask : Fin 4 → Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (centreRel :: seedRelM n words mask).Nodup := by
  rw [seedRelM_eq, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · have := (trunk_axis h).2.2; rw [centreRel_eq] at this; simp at this
    · obtain ⟨k, -, hk⟩ := mem_sides hlen h
      rw [centreRel_eq] at hk
      exact quad_axis hk (by simp) (by simp)
  · refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := (pos_inj h).2.2; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · split
      · exact (side_nodup n (words k)).map (rho_injective k)
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
      intro k k' _ _ hkk
      simp only [Function.onFun]
      intro p hp hp'
      have hsplit : ∀ k'' : Fin 4, p ∈ (if mask k'' then (lanePath n ++ resPos n (words k'')).map
          (rho k'') else []) → Quad k'' p := by
        intro k'' h
        by_cases hm : mask k'' = true
        · rw [if_pos hm] at h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          obtain ⟨h0, h1⟩ := side0 n (hlen k'') hq
          exact quad_rho k'' h0 h1
        · rw [if_neg hm] at h; simp at h
      exact quad_disj hkk (hsplit k hp) (hsplit k' hp')
  · intro a ha b hb hab
    subst hab
    obtain ⟨h0, h1, -⟩ := trunk_axis ha
    obtain ⟨k, -, hk⟩ := mem_sides hlen hb
    exact quad_axis hk h0 h1

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

/-- **The emitted positions are the placed `SEEDC` and `seedRelM` cells**, in order. -/
theorem fullM_pos :
    (fullM ι n y₀ mask words).map SeedCell.position =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
  rw [seedRelM_eq, ← List.cons_append, fullM, List.map_append, List.map_append, movedM_pos,
    centreM_pos, List.map_flatMap, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun p _ => move_zero_eq n y₀ p)
  · congr 1
    funext k
    by_cases hm : mask k = true
    · rw [if_pos hm, if_pos hm, movedM_pos, pieceM_pos, List.map_map]
      exact List.map_congr_left (fun p _ => move_eq n y₀ k p)
    · rw [if_neg hm, if_neg hm]; rfl

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

theorem fullM_nodup : ((fullM ι n y₀ mask words).map SeedCell.position).Nodup := by
  rw [fullM_pos]
  exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)

omit [DecidableEq L] hlen in
theorem mem_fullM_side {k : Fin 4} (hm : mask k = true) {c : SeedCell 3 ℕ}
    (hc : c ∈ pieceM n (words k)) :
    moveCell (qt k) (vOff n y₀) (ι ∘ sideLabel k) c ∈ fullM ι n y₀ mask words :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k, List.mem_finRange k, by rw [if_pos hm]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩)

theorem raw_fullM_moved {k : QuarterTurn} {f : ℕ → L} {c : SeedCell 3 ℕ}
    (hc : moveCell k (vOff n y₀) f c ∈ fullM ι n y₀ mask words) :
    (fullM ι n y₀ mask words).raw (move k (vOff n y₀) c.position) =
      some (mapTile f (rotateTile k c.tile)) :=
  Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

end Platform

theorem rotateDirection_zero (d : Direction 3) : QuarterTurn.zero.rotateDirection d = d := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> rfl

theorem rotateTile_zero {α : Type} (t : TileType 3 α) : rotateTile .zero t = t := by
  funext d
  simp only [rotateTile]
  rw [show QuarterTurn.zero.inverse = .zero from rfl, rotateDirection_zero]

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

theorem tidOf_some (index : PlatformTileIndex platform) {t : PhysicalTile 3 L}
    (h : t ∈ platform.tileSet) : tidOf index (some t) = (index.idOf t h : ℕ) := by
  simp only [tidOf, dif_pos h]

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

theorem r5ValidProgram_seed (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).seed =
      (centreRel :: seedRelM n words mask).map
        (fun r => (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
          SeedPlacementCode)) := by
  simp only [r5ValidProgram, r5Program, r5SeedList, List.map_cons]

/-- Every emitted tile is a platform tile, from the key-level stock hypotheses. -/
theorem fullM_tiles
    (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet) :
    ∀ c ∈ fullM ι n y₀ mask words, c.tile ∈ platform.tileSet := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    change mapTile _ (rotateTile .zero c0.tile) ∈ _
    rw [rotateTile_zero]
    apply hstockC
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · simp [centreTiles]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
      unfold trunkT
      split <;> simp [centreTiles]
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hc
    by_cases hm : mask k = true
    · rw [if_pos hm] at hk
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hk
      apply hstockS k hm
      rcases List.mem_append.mp hc0 with hc0 | hc0
      · left
        rcases List.mem_append.mp hc0 with hc0 | hc0
        · rcases List.mem_append.mp hc0 with hc0 | hc0
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [northCell, northT]; split <;> simp [laneTiles]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
            simp only [westCell, westT]; split <;> simp [laneTiles]
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc0
          simp [riserCell, laneTiles]
      · right
        obtain ⟨i, -, e, he, rfl⟩ := mem_seedManifest.mp hc0
        exact Tile.Construction.Seed.Columns.tile_mem_tileSet he
    · rw [if_neg hm] at hk; simp at hk

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

theorem raw_fullM_placed {r : Position 3} (hr : r ∈ centreRel :: seedRelM n words mask) :
    ∃ t, (fullM ι n y₀ mask words).raw (placeR5 n y₀ r) = some t ∧ t ∈ platform.tileSet := by
  have hp : placeR5 n y₀ r ∈ (fullM ι n y₀ mask words).map SeedCell.position := by
    rw [fullM_pos]; exact List.mem_map_of_mem hr
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp
  refine ⟨c.tile, ?_, fullM_tiles hstockC hstockS c hc⟩
  rw [← hcp]
  exact Manifest.raw_apply_of_mem_of_position_nodup hc (fullM_nodup hlen)

/-- **The decoded program seed is the emitted manifest.** -/
theorem decodeSeed_eq_raw (scalePred : ℕ) (decoder : List (Option ℕ)) :
    (r5ValidProgram scalePred decoder index ι n y₀ mask words).decodeSeed index =
      (fullM ι n y₀ mask words).raw := by
  set prog := r5ValidProgram scalePred decoder index ι n y₀ mask words
  have hseed := r5ValidProgram_seed (index := index) (ι := ι) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) scalePred decoder
  have hpos : prog.seed.map (fun e => e.position 3) =
      (centreRel :: seedRelM n words mask).map (placeR5 n y₀) := by
    rw [hseed, List.map_map]
    exact List.map_congr_left (fun r _ => position_posCode _ _)
  have hnd : (prog.seed.map fun e => e.position 3).Nodup := by
    rw [hpos]; exact (rel_nodup n words mask hlen).map (placeR5_injective n y₀)
  funext p
  by_cases hp : p ∈ (fullM ι n y₀ mask words).map SeedCell.position
  · rw [fullM_pos] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, ht, htm⟩ := raw_fullM_placed hlen hstockC hstockS (y₀ := y₀) hr
    have hmem : (⟨posCode (placeR5 n y₀ r), r5Tid index ι n y₀ mask words r⟩ :
        SeedPlacementCode) ∈ prog.seed := by
      rw [hseed]; exact List.mem_map_of_mem hr
    have h := ProgramData.decodeSeed_eq_of_mem_of_nodup (index := index) hmem hnd
    rw [position_posCode] at h
    rw [h, ht]
    congr 1
    have hid : r5Tid index ι n y₀ mask words r = (index.idOf t htm : ℕ) := by
      unfold r5Tid; rw [ht, tidOf_some index htm]
    rw [hid, index.decodeTileId_of_lt (index.idOf t htm).isLt]
    simp
  · rw [Manifest.raw_apply_none_of_not_mem_position _ _ hp]
    cases hdec : prog.decodeSeed index p with
    | none => rfl
    | some τ =>
        exfalso
        obtain ⟨entry, hmem, hep, -⟩ := ProgramData.decodeSeed_eq_some hdec
        apply hp
        rw [fullM_pos, ← hpos, ← hep]
        exact List.mem_map_of_mem hmem

end Program

end Tile.Construction.Seed.MacroSeedValid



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

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF tileEqB_sound guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem spellG_comp_tag (j : Pass) (p b : Bool) : spellG ∘ tag j p b = spellN j p b :=
  funext (spellG_tag j p b)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

/-- **The driver's stations are the structural source stations**: with the
source spelling, the template of station `b` is `srcStation j p b` translated
by `v`. -/
theorem template_source (j : Pass) (p : Bool) (v : Position 3) (b : Bool) :
    (tdnDriverS (relabel spellG) j p v).template () b =
      (srcStation j p b).map (translateMove v) := by
  rw [srcStation_eq, ← entsN_map]
  simp only [tdnDriverS, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

open Tile.Construction.Native.KeyParams (keySourceCell)

theorem keyEnt_ff : keyEntB false false = true := by decide +kernel

theorem keyEnt_ft : keyEntB false true = true := by decide +kernel

theorem keyEnt_tf : keyEntB true false = true := by decide +kernel

theorem keyEnt_tt : keyEntB true true = true := by decide +kernel

/-- **The key is an entry of the checked station**, at its literal cell. -/
theorem key_ent (p β : Bool) :
    ∃ en ∈ entsN p β, en.c = (2, if β then 17 else 19, -7) ∧ en.t = keyL p := by
  have h : keyEntB p β = true := by
    cases p <;> cases β
    · exact keyEnt_ff
    · exact keyEnt_ft
    · exact keyEnt_tf
    · exact keyEnt_tt
  obtain ⟨en, hen, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨en, hen, hc.1, tileEqB_sound hc.2⟩

theorem P_keyCell (β : Bool) :
    P (2, if β then 17 else 19, -7) = keySourceCell β := by
  funext i
  fin_cases i <;> cases β <;> rfl

/-- **The literal key move is a move of the driver's station template.** -/
theorem key_mem_template {L' : Type} [DecidableEq L'] (F : PhysicalTile 3 GLab → PhysicalTile 3 L')
    (j : Pass) (p : Bool) (v : Position 3) (β : Bool) :
    translateMove v (keySourceCell β, F (relabel (tag j p β) (keyL p))) ∈
      (tdnDriverS F j p v).template () β := by
  obtain ⟨en, hen, hc, ht⟩ := key_ent p β
  simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply]
  exact ⟨en, hen, by rw [hc, ht, P_keyCell]⟩

end Tile.Construction.Passes.Tdn.StructJ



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

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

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

theorem markerB_true : markerB = true := by decide +kernel

theorem gateB_true : gateB = true := by decide +kernel

/-- **The head marker (head role 33) is an entry of the head block** at the
local cell `(-1, 25, -3)`. -/
theorem marker_ent : ∃ en ∈ eH, en.c = (-1, 25, -3) ∧
    en.t = roleTileL (.base (.head markerIdx)) := by
  obtain ⟨en, hen, h⟩ := List.any_eq_true.mp markerB_true
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨en, hen, h.1, tileEqR_sound h.2⟩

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

-- source: Tile.Construction.Seed.ReceiptNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ReceiptNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.MacroSeedGlue (mapTile move moveCell movedM)

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)

open Tile.Construction.Seed.Columns (Entry cellPos colCell colTemplate)

open Tile.Construction.Model.ServiceInstallLayout (Payload gateCell slice Port)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Native.KeyData (tdnGate)

open Tile.Construction.Seed.Inventory (runtimeLabel)

theorem fullM_column {n : ℕ} {y0 : Macro} {mask : Fin 4 → Bool}
    {words : Fin 4 → List Bool}
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    {k : Fin 4} (hm : mask k = true) {i : ℕ} (hi : i < (words k).length)
    {a : Entry} (ha : a ∈ colTemplate branchTemplates (words k) i) :
    (fullM runtimeLabel n y0 mask words).raw
        (move (qt k) (vOff n y0) (cellPos (resOrigin n) i a)) =
      some (framedEntry k a) := by
  apply raw_fullM_moved (c := colCell (resOrigin n) i a) hlen
  apply mem_fullM_side hm
  exact List.mem_append_right _
    (Tile.Construction.Seed.Columns.mem_seedManifest.mpr ⟨i, hi, a, ha, rfl⟩)

end Tile.Construction.Seed.ReceiptNative



end

-- source: Tile.Construction.Seed.ResidueKeys
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ResidueKeys

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (move moveCell movedM mapTile)

open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Model.ServiceInstallLayout (gX gY rotSide)

open Tile.Construction.Seed.Columns (Entry)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedBranch (keyIdx markerIdx gateIdx exitIdx finalIdx)

theorem keyEntry_at : ∀ b f l : Bool,
    (branchTemplates b f l)[keyIdx b f l]? = some (keyEntry b) := by decide +kernel

theorem markerEntry_at : ∀ b l : Bool,
    (branchTemplates b true l)[markerIdx b l]? = some markerEntry := by decide +kernel

theorem gateEntry_at : ∀ b l : Bool,
    (branchTemplates b true l)[gateIdx b l]? = some gateEntry := by decide +kernel

theorem exitEntry_at : ∀ b f : Bool,
    (branchTemplates b f false)[exitIdx b f]? = some exitEntry := by decide +kernel

theorem finalEntry_at : ∀ b f : Bool,
    (branchTemplates b f true)[finalIdx b f]? = some finalEntry := by decide +kernel

theorem keyEntry_mem : ∀ b f l : Bool, keyEntry b ∈ branchTemplates b f l :=
  fun b f l => List.mem_of_getElem? (keyEntry_at b f l)

theorem markerEntry_mem : ∀ b l : Bool, markerEntry ∈ branchTemplates b true l :=
  fun b l => List.mem_of_getElem? (markerEntry_at b l)

theorem gateEntry_mem : ∀ b l : Bool, gateEntry ∈ branchTemplates b true l :=
  fun b l => List.mem_of_getElem? (gateEntry_at b l)

theorem exitEntry_mem : ∀ b f : Bool, exitEntry ∈ branchTemplates b f false :=
  fun b f => List.mem_of_getElem? (exitEntry_at b f)

theorem finalEntry_mem : ∀ b f : Bool, finalEntry ∈ branchTemplates b f true :=
  fun b f => List.mem_of_getElem? (finalEntry_at b f)

open Tile.Construction.Seed.Inventory (labelName runtimeLabel RuntimeOnly)

section Fullm

variable {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

end Fullm

open Tile.Construction.Seed.LaneVacant (ResCell resCol resEnd NeighbourResidue)

section Cut

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.Q6serTable (oddTable)

/-- Coordinates of a carried/parent cell of the Q6SER driver at `qFrame C`. -/
theorem q6_coords (C k : ℕ) (g : Position 3) :
    let q := Position.translate ((oddTable.driver.offset
        (Tile.Construction.Prefix.ReaderRetFrame.qFrame C)).origin k)
      (Position.translate (Tile.Construction.Prefix.ReaderRetFrame.qFrame C) g)
    q 0 = g 0 + 32 * ((C : ℤ) + 1) - 32 * (k : ℤ) ∧ q 1 = g 1 ∧ q 2 = g 2 := by
  have hshift : oddTable.driver.shift = Checker.TreeStock.pos (-32) 0 0 := rfl
  simp only [Driver.offset_origin, Position.translate_apply, Driver.origin_apply, hshift,
    Tile.Construction.Prefix.ReaderRetFrame.qFrame, Checker.TreeStock.pos]
  simp
  ring

/-- **Every occupied cell of the Q6SER entry cut is a residue template cell**: for the word
`W = true :: w` of `C + 2` symbols, each carried guard (read guard of the station's bit, exit
guard) and the launch parent of the driver at `qFrame C` is, in chain-frame coordinates,
`(32 i + e.x, e.y - 17, e.z)` for a template entry `e` of column `i` of `W`. -/
theorem cutOcc_template {C : ℕ} {w : List Bool} (hwl : w.length = C + 1) {q : Position 3}
    (hq : q ∈ (oddTable.driver.offset (Tile.Construction.Prefix.ReaderRetFrame.qFrame
        C)).cutOccupied Tile.Construction.Prefix.Q6serGen.qInitial true w) :
    ∃ i < (true :: w).length, ∃ e ∈ Tile.Construction.Seed.Columns.colTemplate branchTemplates
        (true :: w) i,
      q 0 = 32 * (i : ℤ) + e.x ∧ q 1 = e.y - 17 ∧ q 2 = e.z := by
  unfold Driver.cutOccupied at hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := Tile.Construction.Passes.Declared.mem_listUnion.mp hq
    obtain ⟨pre, hpre⟩ := Driver.mem_stations _ _ _ _ ht
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hq
    change g' ∈ Finset.image (Position.translate (Tile.Construction.Prefix.ReaderRetFrame.qFrame C))
      ({Tile.Construction.Prefix.Q6serGen.readGuard t.2.1,
          Tile.Construction.Prefix.Q6serTable.Table.exitGuard t.2.2.isEmpty} :
        Finset (Position 3)) at hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨h0, h1, h2⟩ := q6_coords C t.2.2.length g
    have hlenW : (true :: w).length = pre.length + 1 + t.2.2.length := by
      rw [hpre]; simp; omega
    have hi : pre.length < (true :: w).length := by omega
    have hbit : (true :: w).getD pre.length false = t.2.1 := by
      rw [hpre, List.getD_eq_getElem _ _ (by simp)]
      simp
    have hk : (t.2.2.length : ℤ) = (C : ℤ) + 1 - pre.length := by
      have : (true :: w).length = C + 2 := by simp [hwl]
      omega
    rcases Finset.mem_insert.mp hg with rfl | hg
    · refine ⟨pre.length, hi, keyEntry t.2.1, ?_, ?_, ?_, ?_⟩
      · show keyEntry t.2.1 ∈ branchTemplates ((true :: w).getD pre.length false) _ _
        rw [hbit]; exact keyEntry_mem _ _ _
      all_goals
        first
        | (rw [h0]; cases t.2.1 <;> simp [keyEntry, Tile.Construction.Prefix.Q6serGen.readGuard,
                                        Checker.TreeStock.pos] <;> omega)
        | (rw [h1]; cases t.2.1 <;> simp [keyEntry, Tile.Construction.Prefix.Q6serGen.readGuard,
            Checker.TreeStock.pos])
        | (rw [h2]; cases t.2.1 <;> simp [keyEntry, Tile.Construction.Prefix.Q6serGen.readGuard,
            Checker.TreeStock.pos])
    · rw [Finset.mem_singleton] at hg
      subst hg
      by_cases hfin : t.2.2 = []
      · have hlast : (pre.length + 1 == (true :: w).length) = true := by
          rw [hlenW, hfin]; simp
        refine ⟨pre.length, hi, finalEntry, ?_, ?_, ?_, ?_⟩
        · show finalEntry ∈ branchTemplates _ _ (pre.length + 1 == (true :: w).length)
          rw [hlast]; exact finalEntry_mem _ _
        · rw [h0]; simp [hfin, finalEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos] at hk ⊢; omega
        · rw [h1]; simp [hfin, finalEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
        · rw [h2]; simp [hfin, finalEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
      · have hnl : (pre.length + 1 == (true :: w).length) = false := by
          have : t.2.2.length ≠ 0 := fun h => hfin (List.eq_nil_of_length_eq_zero h)
          rw [hlenW]; simp; omega
        have hne : t.2.2.isEmpty = false := by simpa using hfin
        refine ⟨pre.length, hi, exitEntry, ?_, ?_, ?_, ?_⟩
        · show exitEntry ∈ branchTemplates _ _ (pre.length + 1 == (true :: w).length)
          rw [hnl]; exact exitEntry_mem _ _
        · rw [h0]; simp [hne, exitEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos]; omega
        · rw [h1]; simp [hne, exitEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
        · rw [h2]; simp [hne, exitEntry, Tile.Construction.Prefix.Q6serTable.Table.exitGuard,
            Checker.TreeStock.pos]
  · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hq
    change g' ∈ Finset.image (Position.translate (Tile.Construction.Prefix.ReaderRetFrame.qFrame C))
      ({Checker.TreeStock.pos (-1) 1 0} : Finset (Position 3)) at hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    rw [Finset.mem_singleton] at hg
    subst hg
    obtain ⟨h0, h1, h2⟩ := q6_coords C w.length (Checker.TreeStock.pos (-1) 1 0)
    refine ⟨0, by simp, gateEntry, gateEntry_mem _ _, ?_, ?_, ?_⟩
    · rw [h0, hwl]; simp [gateEntry, Checker.TreeStock.pos]
    · rw [h1]; simp [gateEntry, Checker.TreeStock.pos]
    · rw [h2]; simp [gateEntry, Checker.TreeStock.pos]

end Cut

end Tile.Construction.Seed.ResidueKeys



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.Platform.platform)
    (index := Tile.Construction.Platform.Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

end Tile.Construction.Seed.Seed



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

/-- The new index decodes exactly the unchanged physical native manifest. -/
theorem simulator_seed_raw :
    (simulator code hcode hseed scalePred decoder).seed =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex = _
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_raw scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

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

-- source: Tile.Construction.Invariant.ReceiverInput
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ReceiverInput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece RunContext RunKind WordVersion NativeFrame Engine HandoffTarget)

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

/-- **A handoff into a TDN pass** comes from a TDN route (bits unchanged) or from a
TRAVEL route whose key's receiver is TDN (bits are the TRAVEL output). -/
theorem handoff_tdn {piece : SourcePiece} {frame : NativeFrame} {ctx : RunContext}
    {frame' : NativeFrame} (h : piece.handoff frame = some (.outgoing ctx frame'))
    {j : Fin 12} {p : Bool} (hk : ctx.kind = .tdn j p) :
    (∃ (w : WordVersion) (pass : Fin 12) (q : Bool),
        piece = .tdnRoute w pass q ∧ ctx.word.bits = w.bits) ∨
    (∃ (w : WordVersion) (par : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
        (key : Tile.Construction.Travel.TrvKey.Key)
        (live : Tile.Construction.Travel.TrvControl.finalKey
          (Engine.finalState (.travel mode) w.bits) = some (.live key)),
        piece = .travelRoute w par mode key live ∧
        (∃ pass, Tile.Construction.Travel.TrvKey.receiver key = .tdn pass) ∧
        ctx.word.bits = Engine.output (.travel mode) w.bits) := by
  cases piece with
  | tdnRoute w pass q =>
      left
      refine ⟨w, pass, q, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output, tdn_output]
      · simp at h
  | travelRoute w par mode key live =>
      right
      refine ⟨w, par, mode, key, live, rfl, ?_⟩
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · rename_i pass hrec
        simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        refine ⟨⟨pass, hrec⟩, ?_⟩
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output]
  | bterm w side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | lift1 w par key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | copy w par pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp at h
  | tdmRoute w pass mode q =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | _ => simp [SourcePiece.handoff] at h

/-- A source piece of TDN kind is a TDN station or a TDN route. -/
theorem tdn_piece {piece : SourcePiece} {j : Fin 12} {p : Bool}
    (hk : piece.context.kind = .tdn j p) :
    (∃ (w : WordVersion) (c : Fin w.bits.length), piece = .tdnStation w j p c) ∨
    (∃ w : WordVersion, piece = .tdnRoute w j p) := by
  cases piece <;> simp [SourcePiece.context] at hk
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inl ⟨_, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inr ⟨_, rfl⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Invariant.ReceiverInput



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

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

end

end Tile.Construction.Tower.PredCell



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

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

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

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Passes.Tdn.IncomingExitCap
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty strict route prefix can only descend through a serial
edge of the identical TDN route and frame. All joins start at index zero;
pending row refinement is confined to OUT stations. -/
theorem route_prior_shape {before after : Occurrence}
    (edge : SourceSuccessor before after) (word : WordVersion) (pass : Fin 12)
    (parity : Bool) (piece : after.source = .tdnRoute word pass parity)
    (q : Position 3)
    (member : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after).prior) :
    before.source = after.source ∧ before.frame = after.frame := by
  rcases edge.graph with ⟨source, frame, _, _⟩ | ⟨_, _, refine, _⟩ |
      ⟨_, _, _, first, _⟩ | ⟨_, _, first, _⟩
  · exact ⟨source, frame⟩
  · cases hb : before.source <;> simp [PendingRefinement, hb, piece] at refine
  · change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun move => after.frame.place move.1) at member
    rw [first] at member
    exact (take_zero_map member).elim
  · change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun move => after.frame.place move.1) at member
    rw [first] at member
    exact (take_zero_map member).elim

/-- Every strict prefix cell of an actual registered TDN route has an
actual earlier registered writer of that same whole route and frame. -/
theorem route_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (route : Occurrence), (T.1 p hp).source = .outgoing route →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      route.source = .tdnRoute word pass parity →
      ∀ q ∈ (AuthSource.outgoing (code := code) (hcode := hcode)
          (hseed := hseed) route).prior,
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (writer : Occurrence),
          (T.1 a (lt_trans ha hp)).source = .outgoing writer ∧
          writer.source = route.source ∧ writer.frame = route.frame ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk route registered word pass parity piece q member
    obtain ⟨_, ⟨_, hseed, hbirth⟩, _, _⟩ := T.2 p hp
    cases parent : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseed a parent
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨before, hbefore, _, edge⟩ := hbirth m parent
      rw [registered] at edge
      generalize hregistered : (restrict T.1 p hp before hbefore).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        change q ∈ ((route.source.moves route.frame.turn).take route.index.val).map
          (fun move => route.frame.place move.1) at member
        rw [outgoingJoin_first successor.graph] at member
        exact (take_zero_map member).elim
      | outgoing previous _ successor =>
        obtain ⟨same, frame⟩ := route_prior_shape successor word pass parity piece q member
        rcases outgoing_prior_step successor member with prior | site
        · obtain ⟨a, ha, writer, hs, hw, hf, hsite⟩ :=
            ih (history.rank before) (hk ▸ hbefore) before (lt_trans hbefore hp) rfl
              previous hregistered word pass parity (same.trans piece) q prior
          exact ⟨a, lt_trans ha hbefore, writer, hs, hw.trans same, hf.trans frame, hsite⟩
        · exact ⟨before, hbefore, previous, hregistered, same, frame, site.symm⟩

/-- Completion of the actual route supplies every listed route cell at
or before its last registered occurrence, including the gate itself. -/
theorem completed_route_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (route : Occurrence) (registered : (T.1 p hp).source = .outgoing route)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : route.source = .tdnRoute word pass parity)
    (last : route.index.val + 1 = (route.source.moves route.frame.turn).length)
    (q : Position 3)
    (listed : q ∈ (route.source.moves route.frame.turn).map
      (fun move => route.frame.place move.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
      (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      writer.source = route.source ∧ writer.frame = route.frame ∧ writer.position = q := by
  have full : q ∈ ((route.source.moves route.frame.turn).take (route.index.val + 1)).map
      (fun move => route.frame.place move.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step route.index.isLt full with prior | site
  · obtain ⟨a, ha, writer, hs, hw, hf, hsite⟩ :=
      route_prior_writer T _ p hp rfl route registered word pass parity piece q prior
    exact ⟨a, le_of_lt ha, writer, hs, hw, hf, hsite⟩
  · exact ⟨p, le_rfl, route, registered, rfl, rfl, site.symm⟩

/-- Given the actual completed incoming gate and literal route-list
membership, the writer and auxiliary receipts are derived from the tower.
The remaining input is geometry only, not an assumed registered writer. -/
theorem incoming_route_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (context : ReceiverContext code) (gate : Occurrence)
    (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (gateRef : context.gate = gate.ref) (need : Need)
    (listed : need.position ∈ (gate.source.moves gate.frame.turn).map
      (fun move => gate.frame.place move.1)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨word, pass, parity, piece, _⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame target
  obtain ⟨a, ha, writer, hs, same, frame, site⟩ :=
    completed_route_writer T p (hc ▸ hp) gate registered word pass parity piece last _ listed
  have earlier : history.rank a < history.rank c := lt_of_le_of_lt ha hp
  refine ⟨{
    recipe := .incoming context .q6 need True.intro gate writer target last gateRef
      (congrArg SourcePiece.context same) frame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source hsource
    have heq : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj hsource
    exact ⟨a, earlier, hs.trans heq⟩
  · intro source hsource
    simp only [Recipe.auxiliary, List.mem_singleton] at hsource
    subst source
    exact ⟨p, hp, registered⟩

/-- The inherited marker is an actual member of every literal TDN route
body. This directly reuses the source's proved marker_ent membership. -/
theorem route_marker_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (turn : Fin 4) :
    Tile.Checker.TreeStock.pos (-1) 25 (-3) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position, _⟩ := Tile.Construction.Passes.Tdn.RouteJ.marker_ent
  let mapTile := GlueLift.liftTile (d := 3) (Tile.Construction.Passes.Tdn.RouteJ.spellT pass parity)
  have hbody : Tile.Construction.Passes.Tdn.RouteJ.mvS mapTile
      (Tile.Construction.Passes.Tdn.RouteJ.sh32 0) entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody mapTile word.bits.length :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨entry, member, rfl⟩))
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS, position,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero] <;> rfl

/-- The actual Q6 handoff frame places the inherited stop at the route's
literal sheared head marker; no independently assumed seam is required. -/
theorem incoming_stop_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true
        context.firstFrame)) :
    context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame
      target
  have position : context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop =
      gate.frame.place (Tile.Checker.TreeStock.pos (-1) 25 (-3)) := by
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> rfl
  rw [position]
  have marker : Tile.Checker.TreeStock.pos (-1) 25 (-3) ∈
      (gate.source.moves gate.frame.turn).map Prod.fst := by
    rw [piece]
    exact route_marker_mem word pass parity gate.frame.turn
  simpa only [List.map_map, Function.comp_def] using
    List.mem_map_of_mem (f := gate.frame.place) marker

/-- The actual outgoingReceiver branch supplies the Q6 stop recipe from
its real earlier route writer and the same real completed gate receipt. -/
theorem incoming_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (need : Need) (site : need.position = context.place
        Tile.Construction.Prefix.ReaderChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨p, hp, _, predecessor⟩ := edge.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    apply incoming_route_cover T c hc p hp context gate beforeSource target last gateRef need
    rw [site]
    exact incoming_stop_listed context gate target

/-- Every requested Q6 need index on the stop branch has its own actual
incoming source cover; no choice of a different need index is used. -/
theorem incoming_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place Tile.Construction.Prefix.ReaderChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_stop_cover T c hc reg edge context column index registered
    firstColumn first m parent _ site

end Tile.Construction.Passes.Tdn.RouteWriters

namespace Tile.Construction.Passes.Tdn.IncomingExitCap

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The nonfinal exit guard is this actual lower-middle route entry. -/
theorem lower_exit_entry : ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo false,
    entry.c = (31, 19, -7) := by
  have slot : ((Tile.Construction.Passes.Tdn.RouteJ.eLo false).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c)[34]? =
      some (31, 19, -7) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- The final cap is this actual lower-first route entry. -/
theorem lower_cap_entry : ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo true,
    entry.c = (31, 18, -6) := by
  have slot : ((Tile.Construction.Passes.Tdn.RouteJ.eLo true).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c)[32]? =
      some (31, 18, -6) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- Preserve the actual local entry through the reverse segment list. -/
theorem lower_entry_route {L : Type} [DecidableEq L]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
        Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 L)
    (n j : Nat) (bound : j < n) (entry : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo (decide (j + 1 = n))) :
    Tile.Construction.Passes.Tdn.RouteJ.mvS M (Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int))
        entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody M n := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨j, ?_, ?_⟩
  · simpa using List.mem_range.mpr bound
  · exact List.mem_map.mpr ⟨entry, List.mem_append_left _ member, rfl⟩

/-- Q6's exit guard shifted by the actual handoff is the corresponding
sheared lower-route cell. This checks coordinates, not a matching face. -/
theorem exit_cell_shift (j : Nat) (final : Bool) :
    Tile.Checker.TreeStock.pos 0 17 (-7) +
        Tile.Construction.Chain.Chain.cp (j : Int) (Tile.Construction.Probe.RowReset.posCell
            (Tile.Construction.Prefix.PrefixReader.exitGuard final)) =
      Tile.Construction.Passes.Out.BtermLiftJ.P
        ((if final then (31, 18, -6) else (31, 19, -7)) + Tile.Construction.Passes.Tdn.RouteJ.sh32
            (j : Int)) := by
  cases final <;> funext d <;> fin_cases d
  · change (0 : Int) + (32 * (j : Int) + 31) = 31 + 32 * (j : Int)
    ring
  · rfl
  · rfl
  · change (0 : Int) + (32 * (j : Int) + 31) = 31 + 32 * (j : Int)
    ring
  · rfl
  · rfl

/-- Every actual lower segment writes its exact Q6 exit/cap coordinate. -/
theorem route_exit_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (turn : Fin 4) (j : Nat) (bound : j < word.bits.length) :
    Tile.Checker.TreeStock.pos 0 17 (-7) +
        Tile.Construction.Chain.Chain.cp (j : Int) (Tile.Construction.Probe.RowReset.posCell
          (Tile.Construction.Prefix.PrefixReader.exitGuard (decide (j + 1 = word.bits.length)))) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  let final := lastColumn word.bits.length j
  have localEntry : ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo final,
      entry.c = (if final then (31, 18, -6) else (31, 19, -7)) := by
    cases final
    · exact lower_exit_entry
    · exact lower_cap_entry
  obtain ⟨entry, member, position⟩ := localEntry
  let M := GlueLift.liftTile (d := 3) (Tile.Construction.Passes.Tdn.RouteJ.spellT pass parity)
  have hbody := lower_entry_route M word.bits.length j bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change Tile.Construction.Passes.Out.BtermLiftJ.P (entry.c +
      Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int)) = _
  rw [position]
  exact (exit_cell_shift j final).symm

/-- The handoff retains both its exact first frame and its word length. -/
theorem incoming_route_data (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true
        context.firstFrame)) :
    ∃ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      gate.source = .tdnRoute word pass parity ∧
      context.firstFrame = gate.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) ∧
      context.fields.word.length = word.bits.length := by
  obtain ⟨word, pass, parity, piece, frame⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame
      target
  obtain ⟨word', pass', parity', piece', bits⟩ :=
      Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have eq : word = word' := (SourcePiece.tdnRoute.inj (piece.symm.trans piece')).1
  refine ⟨word, pass, parity, piece, frame, ?_⟩
  rw [← context.word_eq, bits, ← eq]

/-- The actual incoming route includes every nonfinal Q6 exit guard. -/
theorem incoming_exit_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (j : Nat) (bound : j < context.fields.word.length - 1) :
    context.place (Tile.Construction.Chain.Chain.cp (j : Int)
        (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
            false))) ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame, length⟩ := incoming_route_data context gate target
  have jlt : j < word.bits.length := by omega
  have notLast : j + 1 ≠ word.bits.length := by omega
  have localMember := route_exit_mem word pass parity gate.frame.turn j jlt
  have hfinal : decide (j + 1 = word.bits.length) = false := by simp [notLast]
  rw [hfinal] at localMember
  have placed := List.mem_map_of_mem (f := gate.frame.place) localMember
  rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
      Tile.Construction.Tower.PredSeams.frame_shift_place, piece]
  simpa only [List.map_map, Function.comp_def] using placed

/-- The actual incoming route includes the final Q6 cap. -/
theorem incoming_cap_listed (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true
        context.firstFrame)) :
    context.place (Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap context.C context.M
        context.fields) ∈
      (gate.source.moves gate.frame.turn).map (fun move => gate.frame.place move.1) := by
  obtain ⟨word, pass, parity, piece, frame, length⟩ := incoming_route_data context gate target
  have nonempty : 0 < context.fields.word.length := by
    have h : context.fields.word.length = context.C + 2 := context.fields.full_length
    omega
  have bound : context.fields.word.length - 1 < word.bits.length := by omega
  have last : context.fields.word.length - 1 + 1 = word.bits.length := by omega
  have localMember := route_exit_mem word pass parity gate.frame.turn
    (context.fields.word.length - 1) bound
  have hfinal : decide (context.fields.word.length - 1 + 1 = word.bits.length) = true := by
    simp [last]
  rw [hfinal] at localMember
  have placed := List.mem_map_of_mem (f := gate.frame.place) localMember
  have castLast : ((context.fields.word.length - 1 : Nat) : Int) =
      (context.fields.word.length : Int) - 1 := by omega
  rw [castLast] at placed
  rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
      Tile.Construction.Tower.PredSeams.frame_shift_place, piece]
  set_option backward.isDefEq.respectTransparency false in
  simpa only [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap, List.map_map,
      Function.comp_def] using placed

open Tile.Construction.Passes.Tdn.RouteWriters

/-- At the actual first Q6 entry, either exit/cap position branch obtains
its real route writer and real completed gate auxiliary from the tower. -/
theorem incoming_exit_cap_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (need : Need)
    (site : (∃ j < context.fields.word.length - 1,
        need.position = context.place (Tile.Construction.Chain.Chain.cp (j : Int)
          (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
              false)))) ∨
      need.position = context.place
        (Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap context.C context.M
            context.fields)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨p, hp, _, predecessor⟩ := edge.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    apply incoming_route_cover T c hc p hp context gate beforeSource target last gateRef need
    rcases site with ⟨j, bound, position⟩ | position
    · rw [position]
      exact incoming_exit_listed context gate target j bound
    · rw [position]
      exact incoming_cap_listed context gate target

/-- Any requested unchanged need index in the nonfinal exit branch has
its own actual incoming source cover. -/
theorem incoming_exit_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (j : Nat) (bound : j < context.fields.word.length - 1)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place (Tile.Construction.Chain.Chain.cp (j : Int)
        (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
            false)))) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_exit_cap_cover T c hc reg edge context column index registered
    firstColumn first m parent _ (Or.inl ⟨j, bound, site⟩)

/-- Any requested unchanged need index in the final cap branch has its
own actual incoming source cover. -/
theorem incoming_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place (Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap context.C context.M
          context.fields)) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_exit_cap_cover T c hc reg edge context column index registered
    firstColumn first m parent _ (Or.inr site)

end Tile.Construction.Passes.Tdn.IncomingExitCap



end

-- source: Tile.Construction.Intake.HandoffEntryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.HandoffEntryGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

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

theorem column_zero_of_producer {L c : Nat} (hc : c < L)
    (h : Position.translate (columnOrigin L c) (pos (-1) 1 0) = pos (-1) 1 0) : c = 0 := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc] at h
  have hx := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at hx
  omega

theorem terminal_producer_ne {L : Nat} {x y z : Int} (hL : 0 < L)
    (h : Position.translate (columnOrigin L (L-1)) (pos x y z) = pos (-1) 1 0)
    (hx : 0 ≤ x) : False := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)] at h
  have he := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at he
  omega

/-- At the first move, the literal source producer determines an actual run entry. -/
theorem entry_of_producer (after : Occurrence) (hfirst : after.index.val = 0)
    (hproducer : after.source.producer = pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp only [SourcePiece.producer] at hproducer <;>
    simp only [SourcePiece.context] at hne <;> simp only [IsEntry]
  all_goals try simp only [cbpStationOrigin_eq] at hproducer
  all_goals first
    | exact hfirst
    | (refine ⟨?_,hfirst⟩; apply column_zero_of_producer _ hproducer; omega)
    | exact (terminal_producer_ne (List.length_pos_iff.mpr hne) hproducer (by omega)).elim

theorem frame_place_inj (frame : NativeFrame) {u v : Position 3}
    (h : frame.place u = frame.place v) : u = v := by
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow frame.turn.val)
  exact add_left_cancel h

/-- A handoff gate at the shifted entry producer enters the next run. -/
theorem entry_of_handoff_gate (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (shift : Position 3) (hframe : after.frame = before.frame.shift shift)
    (hgate : before.localMove.1 = shift + pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_producer after hfirst
  have hpos := hsuccessor.position
  change before.frame.place before.localMove.1 = after.frame.place after.predecessorLocal at hpos
  simp only [Occurrence.predecessorLocal,dif_pos hfirst] at hpos
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place,hgate] at hpos
  exact (add_left_cancel (frame_place_inj _ hpos)).symm

/-- All outgoing TDN route handoffs enter column zero of the next run. -/
theorem tdn_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 12} {parity : Bool}
    (hsource : before.source = .tdnRoute word pass parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget
    · simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
      exact htarget.2.symm
    · simp at htarget
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := Tile.Construction.Tower.PredSeams.tdnRoute_last word pass parity
      before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos, Matrix.cons_val_two]

theorem last_of_position {β : Type} {xs : List (Position 3 × β)} {p : Position 3}
    (h : (xs.map Prod.fst).getLast? = some p) : ∃ t, xs.getLast? = some (p,t) := by
  rw [List.getLast?_map] at h
  cases hx : xs.getLast? with
  | none => simp only [hx,Option.map_none,reduceCtorEq] at h
  | some m =>
      simp only [hx,Option.map_some,Option.some.injEq] at h
      exact ⟨m.2,congrArg some (Prod.ext h rfl)⟩

/-- The TRAVEL keyed return ends at its gate for every word length. -/
theorem travelRoute_last (word : WordVersion) (parity :
    Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (j : Fin 4) :
    ∃ t, ((SourcePiece.travelRoute word parity mode key live).moves j).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
      0))).map
      Prod.fst).getLast? = some (pos (-1) 18 0) := by decide +kernel
  have hbody : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,List.map_append,List.getLast?_append,
        hhead,Option.some_or]
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove,List.map_cons]
  exact Tile.Construction.Tower.PredSeams.getLast?_append_of [_] _ hbody

/-- Every TRAVEL keyed-route handoff enters the target run. -/
theorem travel_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
        {mode : Tile.Construction.Travel.TrvKey.Mode}
    {key : Tile.Construction.Travel.TrvKey.Key}
    {live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)}
    (hsource : before.source = .travelRoute word parity mode key live)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 0) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,travelReceiver] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0) hframe
  obtain ⟨t,ht⟩ := travelRoute_last word parity mode key live before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos, Matrix.cons_val_two]

end

end Tile.Construction.Intake.HandoffEntryGeometry



end

-- source: Tile.Construction.Seed.EntryMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Seed.EntryMaterial

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The seed's existing first Q6 frame is the literal moved residue frame,
with the source column coordinates rebased by the existing y = 17 shift. -/
theorem seed_frame_column (branch : Fin 4) (column : Nat)
    (entry : Tile.Construction.Seed.Columns.Entry) :
    (seedQ6FirstFrame code hseed branch).place
        (pos (32 * (column : Int) + entry.x) (entry.y - 17) entry.z) =
      Tile.Construction.Seed.MacroSeedGlue.move (Tile.Construction.Seed.MacroSeedValid.qt branch)
        (Tile.Construction.Seed.MacroSeedValid.vOff code.tiles.length
            (nativeSeedInput code hseed).origin)
        (Tile.Construction.Seed.Columns.cellPos (Tile.Construction.Seed.MacroSeedLane.resOrigin
            code.tiles.length) column entry) := by
  rw [Tile.Construction.Seed.MacroSeedValid.move_eq]
  unfold seedQ6FirstFrame Tile.Construction.Seed.MacroSeedDecode.placeR5
  simp only [Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place]
  funext d
  fin_cases branch <;> fin_cases d <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx,
      Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
          Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, pos,
      Tile.Construction.Seed.Columns.cellPos, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The exact source entry set, including the inherited stop, consists of
genuine entries of the existing native residue template. The four cut
families reuse cutOcc_template; the stop reuses markerEntry_mem. -/
theorem entry_template (context : ReceiverContext code) (point : Position 3)
    (member : point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C
        context.M context.fields) :
    ∃ column < context.fields.word.length,
      ∃ entry ∈ Tile.Construction.Seed.Columns.colTemplate
          Tile.Construction.Seed.MacroSeedBranch.branchTemplates
          context.fields.word column,
        point 0 = 32 * (column : Int) + entry.x ∧
        point 1 = entry.y - 17 ∧ point 2 = entry.z := by
  rw [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc_eq (C := context.C)
      (M := context.M)
    (I := context.fields)] at member
  rcases Finset.mem_union.mp member with cut | stop
  · have htail : context.fields.tailBits.length = context.C + 1 := by
      have hfull := context.fields.full_length
      change (true :: context.fields.tailBits).length = context.C + 2 at hfull
      simp only [List.length_cons] at hfull
      omega
    have hcut : point ∈
        ((Tile.Construction.Prefix.Q6serTable.oddTable.driver.offset
            (Tile.Construction.Prefix.ReaderRetFrame.qFrame context.C)).cutOccupied
          Tile.Construction.Prefix.Q6serGen.qInitial true context.fields.tailBits) := by
      unfold Tile.Construction.Prefix.Q6serTable.Table.driver
      rw [Tile.Construction.Prefix.Q6serTable.odd_localMoves,
          Tile.Construction.Prefix.Q6serTable.odd_luTile,
        Tile.Construction.Prefix.Q6serTable.odd_exitGuard]
      exact cut
    exact Tile.Construction.Seed.ResidueKeys.cutOcc_template htail hcut
  · have hp : point = Tile.Construction.Prefix.ReaderChainMaterial.drpStop :=
      Finset.mem_singleton.mp stop
    subst point
    refine ⟨0, ?_, Tile.Construction.Seed.ResidueKeys.markerEntry, ?_, ?_, ?_, ?_⟩
    · change 0 < (true :: context.fields.tailBits).length
      simp
    · exact Tile.Construction.Seed.ResidueKeys.markerEntry_mem _ _
    all_goals
      norm_num [Tile.Construction.Prefix.ReaderChainMaterial.drpStop,
          Tile.Construction.Seed.ResidueKeys.markerEntry, pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Every indexed Q6 entry need of an actual Initial source has its full
literal seed tile. The retained Initial anchor supplies native activity,
and its word/frame equations transport the existing fullM lookup. -/
theorem seed_initial_need_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (initial : (AuthSource.receiver context (.q6 column index) :
      AuthSource code hcode hseed).Initial parent self)
    (need : Need) (member : need ∈ needs hcode hseed (.receiver context .q6)) :
    Nonempty (SourceCover prev (.receiver context .q6) need) := by
  classical
  obtain ⟨anchor, word, receiver, side, frame, gate, _, _, _, _⟩ := initial
  unfold needs receiverNeeds at member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp member
  obtain ⟨col, hcol, entry, hentry, hx, hy, hz⟩ :=
    entry_template context point (Finset.mem_toList.mp hpoint)
  have hword : context.fields.word = (nativeSeedInput code hseed).words hcode anchor.branch :=
    context.word_eq.symm.trans
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits word)
  rw [hword] at hcol hentry
  have hpoint_eq : point = pos (32 * (col : Int) + entry.x) (entry.y - 17) entry.z := by
    funext d
    fin_cases d
    · exact hx
    · exact hy
    · exact hz
  have hposition : context.place point =
      Tile.Construction.Seed.MacroSeedGlue.move (Tile.Construction.Seed.MacroSeedValid.qt
          anchor.branch)
        (Tile.Construction.Seed.MacroSeedValid.vOff code.tiles.length
            (nativeSeedInput code hseed).origin)
        (Tile.Construction.Seed.Columns.cellPos (Tile.Construction.Seed.MacroSeedLane.resOrigin
            code.tiles.length) col entry) := by
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame, hpoint_eq]
    exact seed_frame_column anchor.branch col entry
  have present : Tile.Construction.Prefix.DecoderWitness.FullAtomAt
      (simulator code hcode hseed).seed
      (context.place point) (Tile.Construction.Seed.ReceiptNative.framedEntry anchor.branch
          entry) := by
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt
    rw [Tile.Construction.Platform.Construction.simulator_seed_raw, hposition]
    exact Tile.Construction.Seed.ReceiptNative.fullM_column
      ((nativeSeedInput code hseed).words_length hcode) anchor.active hcol hentry
  refine ⟨{
    recipe := .seed context .q6 _ True.intro anchor word receiver side frame gate
      (Tile.Construction.Seed.ReceiptNative.framedEntry anchor.branch entry) present
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source hsource
    cases hsource
  · intro source hsource
    simp [Recipe.auxiliary] at hsource

/-- The all-index Q6 EntryRecipeCover seed branch, extracted from the
actual current EdgeData and actual raw seed-parent reference. No Initial,
seed-presence, seam or source-cover producer is assumed separately. -/
theorem seed_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (a : Position 3) (parent : (raw.parent c).atom.ref = .seed a)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have initial := edge.2.1 a parent
  rw [registered] at initial
  exact seed_initial_need_cover (prevOf T c hc) context column index _ _ initial _
    (List.get_mem _ _)

end Tile.Construction.Seed.EntryMaterial



end

-- source: Tile.Construction.Prefix.InitialGateCover
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.InitialGateCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An already classified Initial registration retains the whole seed
anchor and its native seed lookup. SeedGate aligns that lookup with this
exact need; there is no extra seed-presence premise. -/
theorem seed_initial_gate_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hinit : (AuthSource.receiver context (.q6 column index) :
      AuthSource code hcode hseed).Initial parent self)
    (need : Need) (site : need.position = context.place
        Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
    Nonempty (SourceCover prev (.receiver context .q6) need) := by
  obtain ⟨anchor, word, receiver, side, frame, gate, _, _, _, _⟩ := hinit
  have hposition : need.position = seedQ6GatePosition code hseed anchor.branch := by
    rw [site]
    change context.place (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
        Tile.Construction.Tower.BlockedOccupied.seed_gate]
  have present : Tile.Construction.Prefix.DecoderWitness.FullAtomAt
      (simulator code hcode hseed).seed
      need.position anchor.gateTile := by
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt
    rw [hposition]
    exact anchor.gate_present
  refine ⟨{
    recipe := .seed context .q6 need True.intro anchor word receiver side frame gate
      anchor.gateTile present
    writer := ?_
    auxiliary := ?_ }⟩
  · intro s hs
    cases hs
  · intro s hs
    simp [Recipe.auxiliary] at hs

/-- At the actual Q6 entry the raw parent is either the retained native
seed anchor or the final incoming gate. In the incoming case that same
earlier gate supplies both the writer and auxiliary source receipts. -/
theorem initial_gate_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hreg : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (need : Need) (site : need.position = context.place
        Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  rcases hedge with ⟨_, hseedC, hbirthC⟩
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hseedC a href
    rw [hreg] at hi
    exact seed_initial_gate_cover (prevOf T c hc) context column index _ _ hi need site
  | birth m =>
    obtain ⟨p, hp, _, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      cases edge with
      | q6 col old current next => omega
      | q6Column oldColumn currentColumn old current next last zero => omega
    | outgoingReceiver before _ _ _ target last gateRef zeroColumn zero =>
      have gateSite : before.position = need.position := by
        rw [site]
        exact Tile.Construction.Tower.PredSeams.tdnGateSeam before context target last
      refine ⟨{
        recipe := .incoming context .q6 need True.intro before before target last gateRef
          rfl rfl gateSite
        writer := ?_
        auxiliary := ?_ }⟩
      · intro s hs
        cases hs
        exact ⟨p, hp, hps⟩
      · intro s hs
        simp only [Recipe.auxiliary, List.mem_singleton] at hs
        subst s
        exact ⟨p, hp, hps⟩

/-- The actual-index gate branch of the Q6 entry cover. -/
theorem initial_gate_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hreg : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  initial_gate_cover T c hc reg hedge context column index hreg firstColumn first _ site

end Tile.Construction.Prefix.InitialGateCover



end

-- source: Tile.Construction.Passes.Tdn.HandoffEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.HandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- Every actual source successor whose handoff target is a TDN context
is an entry source. The parent is its actual last emitted tile and the
child its actual first tile. -/
theorem tdn_handoff_entry
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1}
    (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val + 1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0)
    {j : Fin 12} {p : Bool} (hkind : after.source.context.kind = .tdn j p) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases Tile.Construction.Invariant.ReceiverInput.handoff_tdn htarget hkind with
    ⟨w,pass,q,hs,-⟩ | ⟨w,par,mode,key,live,hs,-,-⟩
  · exact Tile.Construction.Intake.HandoffEntryGeometry.tdn_handoff_entry before after hs
      hsuccessor htarget hlast hfirst
  · exact Tile.Construction.Intake.HandoffEntryGeometry.travel_handoff_entry before after hs
      hsuccessor htarget hlast hfirst

end

end Tile.Construction.Passes.Tdn.HandoffEntry



end

-- source: Tile.Construction.Passes.Tdn.IncomingReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem not_pending_tdn {before after : Occurrence}
    {pass : Fin 12} {parity : Bool}
    (kind : after.source.context.kind = .tdn pass parity) :
    ¬ PendingRefinement before after := by
  intro pending
  rcases Tile.Construction.Invariant.ReceiverInput.tdn_piece kind with ⟨word, column, piece⟩ | ⟨word, piece⟩ <;>
    cases previous : before.source <;> simp [PendingRefinement, previous, piece] at pending

theorem not_dispatch_tdn {before : Dispatch.Occurrence} {after : Occurrence}
    {pass : Fin 12} {parity : Bool}
    (kind : after.source.context.kind = .tdn pass parity) :
    ¬ Dispatch.OutgoingJoin before after := by
  intro joined
  rcases Tile.Construction.Invariant.ReceiverInput.tdn_piece kind with ⟨word, column, piece⟩ | ⟨word, piece⟩ <;>
    cases previous : before.source <;> simp [Dispatch.OutgoingJoin, previous, piece] at joined

/-- A TDN route cannot be entered by a handoff: the accepted scoped API
forces IsEntry, which is false for the route source. -/
theorem route_predecessor {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {before after : Occurrence}
    (edge : SourceSuccessor before after)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : after.source = .tdnRoute word pass parity) :
    (before.source = .tdnRoute word pass parity ∧ before.frame = after.frame) ∨
    ∃ column : Fin word.bits.length,
      before.source = .tdnStation word pass parity column ∧
      before.frame = after.frame ∧ column.val + 1 = word.bits.length ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length := by
  have kind : after.source.context.kind = .tdn pass parity := by rw [piece] <;> rfl
  rcases edge.graph with ⟨source, frame, next, choice⟩ |
      ⟨frame, next, pending, choice⟩ | ⟨join, frame, last, first, choice⟩ |
      ⟨target, last, first, choice⟩
  · exact Or.inl ⟨source.trans piece, frame⟩
  · exact (not_pending_tdn kind pending).elim
  · rw [piece] at join
    have shape : ∃ column : Fin word.bits.length,
        before.source = .tdnStation word pass parity column ∧
          column.val + 1 = word.bits.length := by
      generalize previous : before.source = source at join
      cases join with
      | tdnReset _ _ _ column final => exact ⟨column, rfl, final⟩
    obtain ⟨column, previous, final⟩ := shape
    exact Or.inr ⟨column, previous, frame, final, last⟩
  · have entry := Tile.Construction.Passes.Tdn.HandoffEntry.tdn_handoff_entry
      (code := code) (hcode := hcode) (hseed := hseed)
      before after edge target last first kind
    have impossible : False := by simpa only [IsEntry, piece] using entry
    exact impossible.elim

/-- A TDN station's actual incoming edge is serial, comes from the final
index of the preceding column, or is the true zero-column/index entry. -/
theorem station_predecessor {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {before after : Occurrence}
    (edge : SourceSuccessor before after)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length)
    (piece : after.source = .tdnStation word pass parity column) :
    (before.source = after.source ∧ before.frame = after.frame ∧
      after.index.val = before.index.val + 1) ∨
    (∃ previousColumn : Fin word.bits.length,
      before.source = .tdnStation word pass parity previousColumn ∧
      before.frame = after.frame ∧ column.val = previousColumn.val + 1 ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length ∧
      after.index.val = 0) ∨
    (column.val = 0 ∧ after.index.val = 0) := by
  have kind : after.source.context.kind = .tdn pass parity := by rw [piece] <;> rfl
  rcases edge.graph with ⟨source, frame, next, choice⟩ |
      ⟨frame, next, pending, choice⟩ | ⟨join, frame, last, first, choice⟩ |
      ⟨target, last, first, choice⟩
  · exact Or.inl ⟨source, frame, next⟩
  · exact (not_pending_tdn kind pending).elim
  · rw [piece] at join
    have shape : ∃ previousColumn : Fin word.bits.length,
        before.source = .tdnStation word pass parity previousColumn ∧
          column.val = previousColumn.val + 1 := by
      generalize previous : before.source = source at join
      cases join with
      | tdnNext _ _ _ previousColumn _ next => exact ⟨previousColumn, rfl, next⟩
    obtain ⟨previousColumn, previous, next⟩ := shape
    exact Or.inr (Or.inl ⟨previousColumn, previous, frame, next, last, first⟩)
  · have entry := Tile.Construction.Passes.Tdn.HandoffEntry.tdn_handoff_entry
      (code := code) (hcode := hcode) (hseed := hseed)
      before after edge target last first kind
    exact Or.inr (Or.inr (by simpa only [IsEntry, piece] using entry))

/-- Every actual registered TDN route has a strictly earlier completed
last station of its own word/pass/parity/frame. -/
theorem completed_station_ancestor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (route : Occurrence), (T.1 p hp).source = .outgoing route →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      route.source = .tdnRoute word pass parity →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (station : Occurrence) (column : Fin word.bits.length),
        (T.1 a (lt_trans ha hp)).source = .outgoing station ∧
        station.source = .tdnStation word pass parity column ∧
        station.frame = route.frame ∧ column.val + 1 = word.bits.length ∧
        station.index.val + 1 = (station.source.moves station.frame.turn).length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk route registered word pass parity piece
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_dispatch_tdn (by rw [piece] <;> rfl) successor.graph).elim
      | outgoing previous _ successor =>
        rcases route_predecessor (code := code) (hcode := hcode) (hseed := hseed)
            successor word pass parity piece with ⟨same, frame⟩ |
            ⟨column, same, frame, final, last⟩
        · obtain ⟨a, ha, station, column, hs, hw, hf, final, last⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity same
          exact ⟨a, lt_trans ha earlier, station, column, hs, hw, hf.trans frame, final, last⟩
        · exact ⟨parent, earlier, previous, column, hparent, same, frame, final, last⟩

/-- Exact source-column/index order yields actual registrations, retaining
whole source pieces and native frames rather than only equal positions. -/
theorem station_index_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (station : Occurrence), (T.1 p hp).source = .outgoing station →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool)
        (column : Fin word.bits.length) (frame : NativeFrame),
      station.source = .tdnStation word pass parity column → station.frame = frame →
      ∀ (targetColumn : Fin word.bits.length)
        (targetIndex : Fin ((SourcePiece.tdnStation word pass parity targetColumn).moves
            frame.turn).length),
      (targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val ≤ station.index.val)) →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
        (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source = .tdnStation word pass parity targetColumn ∧
        writer.frame = frame ∧ writer.index.val = targetIndex.val := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk station registered word pass parity column frame piece placed
      targetColumn targetIndex bound
    by_cases same : targetColumn.val = column.val ∧ targetIndex.val = station.index.val
    · have columns : targetColumn = column := Fin.ext same.1
      subst targetColumn
      exact ⟨p, le_rfl, station, registered, piece, placed, same.2.symm⟩
    have strict : targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val < station.index.val) := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_dispatch_tdn (by rw [piece] <;> rfl) successor.graph).elim
      | outgoing previous _ successor =>
        rcases station_predecessor (code := code) (hcode := hcode) (hseed := hseed)
            successor word pass parity column piece with ⟨samePiece, sameFrame, next⟩ |
            ⟨previousColumn, previousPiece, previousFrame, nextColumn, last, first⟩ | zero
        · have previousBound : targetColumn.val < column.val ∨
              (targetColumn.val = column.val ∧ targetIndex.val ≤ previous.index.val) := by omega
          obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity column frame (samePiece.trans piece)
              (sameFrame.trans placed) targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt earlier), writer, hs, hw, hf, hi⟩
        · have priorFrame : previous.frame = frame := previousFrame.trans placed
          have previousBound : targetColumn.val < previousColumn.val ∨
              (targetColumn.val = previousColumn.val ∧ targetIndex.val ≤ previous.index.val) := by
            by_cases less : targetColumn.val < previousColumn.val
            · exact Or.inl less
            · have columns : targetColumn = previousColumn := Fin.ext (by omega)
              subst targetColumn
              have lengths : (previous.source.moves previous.frame.turn).length =
                  ((SourcePiece.tdnStation word pass parity previousColumn).moves
                      frame.turn).length := by
                rw [previousPiece, priorFrame]
              have finalIndex := last.trans lengths
              exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
          obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity previousColumn frame previousPiece priorFrame
              targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt earlier), writer, hs, hw, hf, hi⟩
        · rcases strict with less | ⟨sameColumn, less⟩ <;> omega

/-- Every requested TDN station source index is strictly earlier than an
actual route occurrence of that same completed pass. -/
theorem station_writer_before_route {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (route : Occurrence) (registered : (T.1 p hp).source = .outgoing route)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : route.source = .tdnRoute word pass parity)
    (targetColumn : Fin word.bits.length)
    (targetIndex : Fin ((SourcePiece.tdnStation word pass parity targetColumn).moves
        route.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (writer : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing writer ∧
      writer.source = .tdnStation word pass parity targetColumn ∧
      writer.frame = route.frame ∧ writer.index.val = targetIndex.val := by
  obtain ⟨terminal, earlier, station, column, hs, hw, hf, final, last⟩ :=
    completed_station_ancestor T _ p hp rfl route registered word pass parity piece
  have bound : targetColumn.val < column.val ∨
      (targetColumn.val = column.val ∧ targetIndex.val ≤ station.index.val) := by
    by_cases less : targetColumn.val < column.val
    · exact Or.inl less
    · have columns : targetColumn = column := Fin.ext (by have h := targetColumn.isLt; omega)
      subst targetColumn
      have lengths : (station.source.moves station.frame.turn).length =
          ((SourcePiece.tdnStation word pass parity column).moves route.frame.turn).length := by
        rw [hw, hf]
      have finalIndex := last.trans lengths
      exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
  obtain ⟨a, ha, writer, source, same, frame, index⟩ :=
    station_index_writer T _ terminal (lt_trans earlier hp) rfl station hs
      word pass parity column route.frame hw hf targetColumn targetIndex bound
  exact ⟨a, lt_of_le_of_lt ha earlier, writer, source, same, frame, index⟩

/-- Exact retained source/index/frame determines the complete framed move,
so this projection uses source genealogy rather than position injectivity. -/
theorem station_writer_position (writer : Occurrence) (word : WordVersion)
    (pass : Fin 12) (parity : Bool) (column : Fin word.bits.length) (frame : NativeFrame)
    (index : Fin ((SourcePiece.tdnStation word pass parity column).moves frame.turn).length)
    (piece : writer.source = .tdnStation word pass parity column)
    (placed : writer.frame = frame) (slot : writer.index.val = index.val) :
    writer.position = frame.place
      (((SourcePiece.tdnStation word pass parity column).moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  simp only [piece, placed, slot, List.get_eq_getElem]

end Tile.Construction.Passes.Tdn.IndexedWriters

namespace Tile.Construction.Passes.Tdn.IncomingReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem bitAt_original (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.bitAt context.fields column.val =
        context.original.bits.get column := by
  unfold Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.bitAt
  rw [← context.word_eq, List.getElem?_eq_getElem column.isLt] <;> rfl

/-- Exact classification of the unchanged inputReadCells arm. -/
theorem input_read_iff (context : ReceiverContext code) (point : Position 3) :
    point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells context.C context.M
        context.fields ↔
      ∃ column : Fin context.original.bits.length, point = readLocal context column := by
  change point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells
      (receiverC code.tiles.length)
    (receiverM code.tiles.length) context.fields ↔ _
  unfold Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells
  constructor
  · intro member
    obtain ⟨j, bound, rfl⟩ := Finset.mem_image.mp member
    have hj : j < context.original.bits.length := by
      rw [context.word_eq]
      exact Finset.mem_range.mp bound
    refine ⟨⟨j, hj⟩, ?_⟩
    unfold readLocal
    rw [bitAt_original context ⟨j, hj⟩]
  · rintro ⟨column, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨column.val, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      rw [← context.word_eq]
      exact column.isLt
    · unfold readLocal
      rw [bitAt_original context column]

/-- Classify a requested read-cut position through the exact original word. -/
theorem read_cut_classification (context : ReceiverContext code) (need : Need)
    (point : Position 3)
    (read : point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells context.C
        context.M context.fields)
    (site : need.position = context.place point) :
    ∃ column : Fin context.original.bits.length, need.position = readSite context column := by
  obtain ⟨column, same⟩ := (input_read_iff context point).mp read
  exact ⟨column, site.trans (congrArg context.place same)⟩

/-- Existing native template membership, transported by template_source only. -/
theorem source_key_mem (pass : Fin 12) (parity bit : Bool) :
    (Tile.Construction.Native.KeyParams.keySourceCell bit, stationKey pass parity bit) ∈
      Tile.Construction.Passes.Tdn.StructJ.srcStation pass parity bit := by
  have member := Tile.Construction.Passes.Tdn.StructJ.key_mem_template
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Tdn.StructJ.spellG)
    pass parity 0 bit
  rw [Tile.Construction.Passes.Tdn.StructJ.template_source] at member
  simpa [stationKey, translateMove, Position.translate] using member

theorem stationReadMove_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    stationReadMove word pass parity column turn ∈
      (SourcePiece.tdnStation word pass parity column).moves turn := by
  unfold SourcePiece.moves shiftMoves stationReadMove
  apply List.mem_map.mpr
  refine ⟨(Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get column)),
    stationKey pass parity (word.bits.get column)), ?_, rfl⟩
  exact List.mem_map.mpr ⟨_, source_key_mem pass parity (word.bits.get column), rfl⟩

/-- A genuine source-list ordinal, retaining equality of the complete move. -/
theorem stationReadMove_index (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    ∃ index : Fin ((SourcePiece.tdnStation word pass parity column).moves turn).length,
      ((SourcePiece.tdnStation word pass parity column).moves turn).get index =
        stationReadMove word pass parity column turn :=
  List.mem_iff_get.mp (stationReadMove_mem word pass parity column turn)

theorem incoming_bits_frame (context : ReceiverContext code) (gate : Occurrence)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true
        context.firstFrame)) :
    context.original.bits = word.bits ∧
      context.firstFrame = gate.frame.shift (pos 0 17 (-7)) := by
  obtain ⟨other, otherPass, otherParity, otherPiece, bits⟩ :=
      Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have same : word = other := (SourcePiece.tdnRoute.inj (piece.symm.trans otherPiece)).1
  obtain ⟨_, _, _, _, frame⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame target
  exact ⟨bits.trans (congrArg WordVersion.bits same.symm), frame⟩

/-- The handoff shift is exactly the native station-key height and shear. -/
theorem read_cell_shift (length column : Nat) (bound : column < length) (bit : Bool) :
    pos 0 17 (-7) + Tile.Construction.Chain.Chain.cp (column : Int)
      (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.Q6serGen.readGuard bit)) =
      Position.translate (columnOrigin length column)
          (Tile.Construction.Native.KeyParams.keySourceCell bit) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq bound]
  cases bit <;> funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Native.KeyParams.keySourceCell, Tile.Construction.Chain.Chain.cp,
        Tile.Construction.Chain.Chain.cellPos,
      Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col,
          Tile.Construction.Probe.RowReset.posCell,
      Tile.Construction.Prefix.Q6serGen.readGuard, Position.translate, pos, Matrix.vecHead,
          Matrix.vecTail] <;> ring

/-- Preserve the given handoff's actual word/pass/parity, the corresponding original
column and bit, and an exact source-list index of its whole native key move. -/
theorem incoming_read_station_index (context : ReceiverContext code) (gate : Occurrence)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (column : Fin context.original.bits.length) :
    ∃ sourceColumn : Fin word.bits.length,
      sourceColumn.val = column.val ∧
      word.bits.get sourceColumn = context.original.bits.get column ∧
      ∃ index : Fin ((SourcePiece.tdnStation word pass parity sourceColumn).moves
          gate.frame.turn).length,
        ((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get index =
          stationReadMove word pass parity sourceColumn gate.frame.turn ∧
        gate.frame.place
          (((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get
              index).1 =
          readSite context column := by
  obtain ⟨bits, frame⟩ := incoming_bits_frame context gate word pass parity piece target
  let sourceColumn : Fin word.bits.length := ⟨column.val, by rw [← bits]; exact column.isLt⟩
  have sameBit : word.bits.get sourceColumn = context.original.bits.get column :=
    (Tile.Construction.Tower.PredCell.get_congr_list bits column sourceColumn rfl).symm
  obtain ⟨index, sameMove⟩ := stationReadMove_index word pass parity sourceColumn gate.frame.turn
  refine ⟨sourceColumn, rfl, sameBit, index, sameMove, ?_⟩
  rw [sameMove]
  unfold stationReadMove readSite readLocal
  rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
      Tile.Construction.Tower.PredSeams.frame_shift_place]
  change gate.frame.place (Position.translate (columnOrigin word.bits.length sourceColumn.val)
    (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get sourceColumn))) = _
  rw [sameBit]
  exact congrArg gate.frame.place
    (read_cell_shift word.bits.length sourceColumn.val sourceColumn.isLt
      (context.original.bits.get column)).symm

/-- Existential form convenient for the actual outgoingReceiver edge assembly. -/
theorem incoming_read_source (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (column : Fin context.original.bits.length) :
    ∃ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      gate.source = .tdnRoute word pass parity ∧
      ∃ (sourceColumn : Fin word.bits.length)
        (index : Fin ((SourcePiece.tdnStation word pass parity sourceColumn).moves
            gate.frame.turn).length),
        gate.frame.place
          (((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get
              index).1 =
          readSite context column := by
  obtain ⟨word, pass, parity, piece, _⟩ := Tile.Construction.Tower.PredSeams.handoff_q6_frame target
  obtain ⟨sourceColumn, _, _, index, _, site⟩ :=
    incoming_read_station_index context gate word pass parity piece target column
  exact ⟨word, pass, parity, piece, sourceColumn, index, site⟩

end

end Tile.Construction.Passes.Tdn.IncomingReadGeometry

namespace Tile.Construction.Passes.Tdn.IncomingReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Tdn.IndexedWriters Tile.Construction.Passes.Tdn.IncomingReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A literal station source index is realized by an actual earlier
registration before the retained completed gate; both recipe receipts
come from that same tower. No writer receipt is assumed. -/
theorem incoming_station_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (context : ReceiverContext code) (gate : Occurrence)
    (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (gateRef : context.gate = gate.ref)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.tdnStation word pass parity column).moves gate.frame.turn).length)
    (need : Need)
    (site : gate.frame.place
        (((SourcePiece.tdnStation word pass parity column).moves gate.frame.turn).get index).1 =
      need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
    station_writer_before_route T p (hc ▸ hp) gate registered word pass parity piece column index
  have earlier : history.rank a < history.rank c := lt_trans ha hp
  have sameContext : writer.source.context = gate.source.context := by
    rw [hw, piece] <;> rfl
  have writerSite : writer.position = need.position :=
    (station_writer_position writer word pass parity column gate.frame index hw hf hi).trans site
  refine ⟨{
    recipe := .incoming context .q6 need True.intro gate writer target last gateRef
      sameContext hf writerSite
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, earlier, hs.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- The real outgoingReceiver edge supplies both the earlier gate and
its completed-pass station writer for any original input read column. -/
theorem incoming_read_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (readColumn : Fin context.original.bits.length) (need : Need)
    (site : need.position = readSite context readColumn) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  have first : column.val = 0 ∧ index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  obtain ⟨p, hp, _, predecessor⟩ := edgeData.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    obtain ⟨word, pass, parity, piece, sourceColumn, sourceIndex, sourceSite⟩ :=
      incoming_read_source context gate target readColumn
    exact incoming_station_cover T c hc p hp context gate beforeSource target last gateRef
      word pass parity piece sourceColumn sourceIndex need (sourceSite.trans site.symm)

/-- The caller's exact unchanged need index, on the original read-site branch. -/
theorem incoming_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (readColumn : Fin context.original.bits.length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      readSite context readColumn) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_read_cover T c hc reg edgeData context column index registered entry
    m parent readColumn _ site

/-- The exact original inputReadCells arm can be used without choosing
an arbitrary column or asserting an output bit. -/
theorem incoming_read_cut_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (point : Position 3)
    (read : point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.inputReadCells context.C
        context.M context.fields)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position = context.place point) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  obtain ⟨readColumn, same⟩ := read_cut_classification context _ point read site
  exact incoming_read_branch T c hc reg edgeData context column index registered entry
    m parent i readColumn same

end Tile.Construction.Passes.Tdn.IncomingReadCover



end

-- source: Tile.Construction.Prefix.EntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial Tile.Construction.Passes.Cbp.MaterialStep

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original Q6 cut need at an actual entry has an actual source
recipe. The raw seed arm and all five incoming cut arms retain the caller's
same need index; entry itself supplies the initial column and source index. -/
theorem q6_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have first : column.val = 0 ∧ index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases parent : (raw.parent c).atom.ref with
  | seed a =>
    exact Tile.Construction.Seed.EntryMaterial.seed_entry_cover T c hc reg edge
      context column index registered a parent i
  | birth m =>
    have member := List.get_mem (needs hcode hseed (.receiver context .q6)) i
    have listed : (needs hcode hseed (.receiver context .q6)).get i ∈
        (Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc (receiverC code.tiles.length)
          (receiverM code.tiles.length) context.fields).toList.map
            (fun point => (⟨.cut, context.place point⟩ : Need)) := by
      simpa only [needs, receiverNeeds, ReceiverContext.C, ReceiverContext.M] using member
    obtain ⟨point, pointMem, sameNeed⟩ := List.mem_map.mp listed
    have site : ((needs hcode hseed (.receiver context .q6)).get i).position =
        context.place point := (congrArg Need.position sameNeed).symm
    have inside := Finset.mem_toList.mp pointMem
    simp only [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc, Finset.mem_union,
        Finset.mem_singleton] at inside
    rcases inside with (((read | exits) | cap) | gate) | stop
    · exact Tile.Construction.Passes.Tdn.IncomingReadCover.incoming_read_cut_branch T c hc reg edge
        context column index registered entry m parent i point read site
    · obtain ⟨j, bound, equal⟩ := Finset.mem_image.mp exits
      apply Tile.Construction.Passes.Tdn.IncomingExitCap.incoming_exit_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i j
        (Finset.mem_range.mp bound)
      exact site.trans (congrArg context.place equal.symm)
    · exact Tile.Construction.Passes.Tdn.IncomingExitCap.incoming_cap_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i
        (site.trans (congrArg context.place cap))
    · exact Tile.Construction.Prefix.InitialGateCover.initial_gate_branch T c hc reg edge
        context column index registered first.1 first.2 i
        (site.trans (congrArg context.place gate))
    · exact Tile.Construction.Passes.Tdn.RouteWriters.incoming_stop_branch T c hc reg edge
        context column index registered first.1 first.2 m parent i
        (site.trans (congrArg context.place stop))

/-- The entire Q6 family in the original EntryRecipeCover binders.
The exact stage equality recovers the actual receiver context and transports
the whole dependent needs family, including its unchanged requested index. -/
theorem q6_family_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (context : ReceiverContext code)
    (hstage : stage reg.source = some (.receiver context .q6))
    (i : Fin (needs hcode hseed (.receiver context .q6)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have tag := congrArg (fun target : Option (Stage code) => match target with
    | some (.receiver _ .q6) => true | _ => false) hstage
  cases registered : reg.source with
  | receiver actual role =>
    cases role
    case q6 column index =>
      have same : (Stage.receiver actual .q6 : Stage code) = .receiver context .q6 := by
        simpa only [registered, stage, Option.some.injEq] using hstage
      have actualCover := q6_entry_cover T c hc reg edge
        actual column index registered entry
      have transport := congrArg (fun target : Stage code =>
        ∀ j : Fin (needs hcode hseed target).length,
          Nonempty (SourceCover (prevOf T c hc) target ((needs hcode hseed target).get j))) same
      exact (Eq.mp transport actualCover) i
    all_goals simp [registered, stage] at tag
  | selectStation after choice => simp [registered, stage] at hstage
  | selectReturn after choice => simp [registered, stage] at hstage
  | outgoing after => simp [registered, stage] at hstage
  | dispatch after => cases hs : after.source <;> simp [registered, stage, hs] at tag

end

end Tile.Construction.Prefix.EntryRecipeCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EntryRecipeCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source)
    (context : ReceiverContext code)
    (hstage : stage reg.source = some (.receiver context .q6))
    (i : Fin (needs hcode hseed (.receiver context .q6)).length),
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  @Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover_proof
end
