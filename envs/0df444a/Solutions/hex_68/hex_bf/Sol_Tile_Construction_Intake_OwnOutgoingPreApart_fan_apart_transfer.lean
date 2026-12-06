-- Prove2me | solution 1 for Tile.Construction.Intake.OwnOutgoingPreApart.fan_apart_transfer
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:17:12.592681+00:00
-- url     : https://prove2.me/submissions/ba8ac055-3df9-4914-9c63-d59ee1bab41d

import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
import Definitions.hex_d9.hex_1c.Def_Tile_Construction_Select_ContinuationConsistent
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_8c.hex_dc.Def_Tile_Construction_Dispatch_RootPhysicalFields_grp
import Definitions.hex_7c.hex_77.Def_Tile_Construction_Passes_Fan_OutApart
import Theorems.hex_d2.hex_84.Thm_Tile_Construction_Passes_Cbp_Level_cbpLevel_ok
import Theorems.hex_3c.hex_64.Thm_Tile_Construction_Passes_Fan_Level_fanLevel_ok
import Theorems.hex_31.hex_bd.Thm_Tile_Construction_Passes_Fan_OutLevel_fan_out_ok
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.String.Basic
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Data.List.Monad
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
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
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Tactics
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

theorem boxB_mem {A : List Pt} (h : boxB A = true) {p : Pt} (hp : p ∈ A) : InBox p := by
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem disjB_sound {A B : List Pt} {v : Pt} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) {a b : Pt} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b + v := by
  intro hab
  have ha' : InBox (a - v) := by
    have e : a - v = b := by rw [hab]; exact add_sub_cancel_right b v
    rw [e]; exact boxB_mem hB hb
  have hb' : InBox (b + v) := by rw [← hab]; exact boxB_mem hA ha
  have h1 := List.all_eq_true.mp h a (List.mem_filter.mpr ⟨ha, by simpa using ha'⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_filter.mpr ⟨hb, by simpa using hb'⟩)
  simp only [decide_eq_true_eq] at h2
  exact h2 hab

@[simp] theorem X_zero : X 0 = 0 := by simp [X]

theorem mem_fam {as : List ℕ} {C : ℕ → List Pt} {p : Pt} :
    p ∈ fam as C ↔ ∃ a ∈ as, ∃ q ∈ C a, p = q + X a := by
  simp only [fam, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩

/-- Coordinates of an equation between two anchored points. -/
theorem coords {q q' w : Pt} {a b : ℕ} (e : q + X a = q' + X b + w) :
    q.1 + 32 * (a : ℤ) = q'.1 + 32 * (b : ℤ) + w.1 ∧ q.2.1 = q'.2.1 + w.2.1 ∧
      q.2.2 = q'.2.2 + w.2.2 := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e
  simp only
  omega

/-- Two boxed points at anchors more than one column apart are apart (any shift `w` with no
`x` component). -/
theorem near {q q' w : Pt} {a b : ℕ} (hq : InBox q) (hq' : InBox q') (hw : w.1 = 0)
    (e : q + X a = q' + X b + w) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨e1, -, -⟩ := coords e
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨h1', h2', -⟩ := hq'
  omega

/-- A check closes an anchored equation: `a = b + δ` gives `q = q' + (32 (b - a), 0, 0) + w`. -/
theorem close {A B : List Pt} {v w q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a) + w.1, w.2.1, w.2.2)) (e : q + X a = q' + X b + w) : False := by
  apply disjB_sound hA hB h hq hq'
  obtain ⟨e1, e2, e3⟩ := coords e
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only at e1 e2 e3
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

theorem LevelData.mem_cells {D : LevelData} {β : ℕ → Bits} {L : ℕ} {p : Pt} :
    p ∈ D.cells β L ↔ ∃ c a, c.Occ L a ∧ ∃ q ∈ D.part β c a, p = q + X a := by
  simp only [LevelData.cells, List.mem_append, mem_fam, List.mem_range, List.mem_reverse,
    List.mem_map]
  constructor
  · rintro (⟨a, ha, q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨a, ha, q, hq, rfl⟩ | hp)
    · exact ⟨.st, a, ha, q, hq, rfl⟩
    · exact ⟨.lst, L - 1, rfl, q, hq, rfl⟩
    · exact ⟨.nl, a, (by show a + 1 < L; omega), q, hq, rfl⟩
    · exact ⟨.fst, 0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  · rintro ⟨c, a, hc, q, hq, rfl⟩
    cases c
    · exact Or.inl ⟨a, hc, q, hq, rfl⟩
    · exact Or.inr (Or.inl ⟨q, hq, by rw [show a = L - 1 from hc]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, (by have : a + 1 < L := hc; omega), q, hq, rfl⟩))
    · have ha : a = 0 := hc
      subst ha
      exact Or.inr (Or.inr (Or.inr (by rw [X_zero, add_zero]; exact hq)))

theorem LevelData.part_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (c : Part) (a : ℕ) : boxB (D.part β c a) = true := by
  cases c
  · exact hD.bS _ (hβ a)
  · exact hD.bL
  · exact hD.bN
  · exact hD.bF

theorem pairOK_part {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) {β β' : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (hβ' : ∀ a, β' a ∈ D'.dom) {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a)
    (hc' : c'.Occ L a') (hd : a' = a ∨ a' = a + 1 ∨ a = a' + 1) :
    PairPart D D' dz couple β β' c c' a a' ((a' : ℤ) - a) := by
  intro hcpl
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  have g2 := fun a => h2 _ (hβ a)
  have g3 := fun a => h3 _ (hβ' a)
  have g12 := fun a => h12 _ (hβ a)
  have g13 := fun a => h13 _ (hβ' a)
  have g19 := fun a => h19 _ (hβ a)
  have g20 := fun a => h20 _ (hβ' a)
  rcases hd with rfl | rfl | rfl
  · rw [sub_self]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact (g2 _).1.1 | exact (g2 _).1.2 | exact (g2 _).2
      | exact (g3 _).1.1 | exact (g3 _).1.2 | exact (g3 _).2
      | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
      | (rcases h1 _ (hβ _) _ (hβ' _) with h | h
         · rw [hcpl rfl rfl (sub_self _)] at h; exact absurd h (by decide)
         · exact h)
  · have e : (((a + 1 : ℕ) : ℤ) - a) = 1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h11 _ (hβ _) _ (hβ' _)
      | exact (g12 _).1 | exact (g12 _).2 | exact (g13 _).1 | exact (g13 _).2
      | exact h14 | exact h15 | exact h16 | exact h17
  · have e : ((a' : ℤ) - ((a' + 1 : ℕ) : ℤ)) = -1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h18 _ (hβ _) _ (hβ' _)
      | exact (g19 _).1 | exact (g19 _).2 | exact (g20 _).1 | exact (g20 _).2
      | exact h21 | exact h22 | exact h23 | exact h24

/-- **Consecutive levels are disjoint**, given the bit coupling of every shared column. -/
theorem pair_disjoint {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) (hD : D.OK) (hD' : D'.OK) {β β' : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (hβ' : ∀ a, β' a ∈ D'.dom)
    (hc : ∀ a, couple (β a) (β' a) = true) (L : ℕ) :
    List.Disjoint (D.cells β L) ((D'.cells β' L).map (· + up dz)) := by
  intro p hp hp'
  obtain ⟨c, a, hca, q, hq, rfl⟩ := LevelData.mem_cells.mp hp
  obtain ⟨r, hr, e⟩ := List.mem_map.mp hp'
  obtain ⟨c', a', hca', q', hq', rfl⟩ := LevelData.mem_cells.mp hr
  have e' : q + X a = q' + X a' + up dz := e.symm
  have hb := boxB_mem (D.part_box hD hβ c a) hq
  have hb' := boxB_mem (D'.part_box hD' hβ' c' a') hq'
  have hd : a = a' ∨ a = a' + 1 ∨ a' = a + 1 := near hb hb' rfl e'
  have hd' : a' = a ∨ a' = a + 1 ∨ a = a' + 1 := by omega
  have hpp := pairOK_part h hβ hβ' hca hca' hd'
  refine close (D.part_box hD hβ c a) (D'.part_box hD' hβ' c' a') (hpp ?_) hq hq'
    (by simp [V, up]) e'
  intro h1 h2 h3
  have : a = a' := by omega
  subst this
  exact hc a

end Tile.Construction.Passes.Cbp.GridNodup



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

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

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

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem stationPiece_positions (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      stationPositions p b (output s b) := by
  simp only [stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, excursion_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **The slot points do not depend on the side.** -/
theorem slotPts_side (side : Fin 4) (odd b bp : Bool) :
    slotPts side odd b bp = slotPts 0 odd b bp := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment polyFrom)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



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

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Fan.Level
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

/-- The cells of a station are the source station positions of the transition's written bits
(`Tile.Construction.Passes.Fan.Positions.stationPiece_positions`): the control state enters only
through `output s b`. -/
theorem pts_stationPiece (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      (Tile.Construction.Passes.Fan.Positions.stationPositions p b
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).map toPt := by
  rw [← Tile.Construction.Passes.Fan.Positions.stationPiece_positions, List.map_map]
  rfl

/-- The written bits depend on the state only through its class (the 27-state machine table). -/
theorem output_class : ∀ (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    Tile.Construction.Passes.Fan.StructuralMachine.output s b =
        Tile.Construction.Passes.Fan.StructuralMachine.output (repState (stateClass s)) b := by
  intro s b
  rw [← Tile.Construction.Passes.Fan.StructuralStateCode.stateOfRank_stateRank s]
  generalize Tile.Construction.Passes.Fan.Core.stateRank s = k
  revert k b
  decide

/-- **The station cells depend on the state only through its class.** -/
theorem stationPts_class : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      pts (Tile.Construction.Passes.Fan.Station.stationPiece p (repState (stateClass s)) b) := by
  intro p s b
  rw [pts_stationPiece, pts_stationPiece, output_class]

end Tile.Construction.Passes.Fan.Level

namespace Tile.Construction.Passes.Fan.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB segBox cornerBoxes segsOf apartAllB)

end Tile.Construction.Passes.Fan.Level.Boxes

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Boxes

end Tile.Construction.Passes.Fan.Level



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

theorem middle_west_piece_shift (p : Parity) (x : Int) :
    westRoutePiece p x =
      (westRoutePiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    simp [westRoutePiece,translateMove,Position.translate,pos]
    omega

attribute [local irreducible] Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity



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

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Passes.Out.WindowGate
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.WindowGate

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates (GenKind chainRoles kinds0 kinds1 kinds3 kindCells)

/-- `place` is injective in the turned point. -/
theorem place_inj {n : ℕ} {b : Position 3} {s s' : ℕ} {v w : Pt}
    (h : place n b s v = place n b s' w) : rot v s = rot w s' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [place] at h0 h1 h2
  generalize rot v s = p at h0 h1 h2 ⊢
  generalize rot w s' = q at h0 h1 h2 ⊢
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp [vec] at h0 h1 h2
  simp only [Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

end Tile.Construction.Passes.Out.WindowGate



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

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem fanWord_length {root : Root} (h : AnchoredRoot code hcode hseed root) :
    root.fanWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  show (root.rawPhaseWord (root.content.n + 1)).length = _
  rw [rawPhaseWord_length, anchored_length h]

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Pointwise equality on an exact index list preserves its full concatenated blocks. -/
theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a,a ∈ l → f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- Source rotations are injective, via the checked native quarter turn. -/
theorem rot_injective (s : Nat) : Function.Injective
    (fun u : Tile.Construction.Model.Scale.Pt => Tile.Construction.Model.Scale.rot u s) := by
  intro u v he
  have hv := congrArg Tile.Construction.Chain.RetentionHome.vec he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.vec_rot,
      Tile.Construction.Passes.Out.OutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow (s%4)) hv
  have hp := congrArg ptOf hw
  rcases u with ⟨ux,uy,uz⟩
  rcases v with ⟨vx,vy,vz⟩
  simpa [ptOf,Tile.Construction.Chain.RetentionHome.vec] using hp

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Passes.Fan.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Fan.Level

noncomputable section

/-- Actual FAN placement, without a caller-supplied final-state premise. -/
theorem fanMoves_eq (root : Root) (bay : Fin 3) :
    Tile.Construction.Intake.DeliveryMoves.fanMoves root bay =
        placed root.fanFrame (sourceRow root bay) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fanMoves,sourceRow,pieceMoves,
      Dispatch.SourcePiece.frame,
    Dispatch.SourcePiece.moves,placed,List.map_append,List.map_flatMap,List.map_take]

theorem fanWord_pos (root : Root) : 0 < root.fanWord.bits.length := by
  change 0 < (true :: _).length
  simp

theorem fanBeta_dom (root : Root) (bay : Fin 3) :
    ∀ a, fanBeta root a ∈ (fanLevel root.fanParity bay).dom := by
  intro a
  by_cases h : a < root.fanWord.bits.length
  · simp only [fanBeta,dif_pos h,fanLevel,fanDom]
    generalize root.fanWord.bits[a]'h = b
    generalize stateClass (root.fanStateAt a) = c
    cases b <;> fin_cases c <;> simp
  · simp [fanBeta,h,fanLevel,fanDom]

theorem serial_pts (xs : List Pt) (pr : Pt)
    (incoming : Tile.Construction.Passes.Fan.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Fan.Core.Label)
    (fp : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) :
    pts (Tile.Construction.Passes.Fan.Route.serialPiece xs pr incoming edge fp) = xs := by
  apply List.ext_getElem
  · simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece]
  · intro i hi hj
    simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.Route.point,Tile.Construction.Passes.Cbp.Level.toPt,
      Tile.Checker.TreeStock.pos]

theorem translate_cells {K : Type} (xs : List
    (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) (a : Nat) :
    cells (xs.map fun m =>
      (Position.translate (Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0) m.1,m.2)) =
      (pts xs).map (· + X a) := by
  simp only [cells,pts,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro m _
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Passes.Cbp.Level.toPt,
      Position.translate,Tile.Checker.TreeStock.pos,X,add_comm]
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,
      Tile.Construction.Passes.Cbp.Level.toPt,Position.translate,Tile.Checker.TreeStock.pos,X]

theorem tail_cells (p : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(a:Int)+31)) =
      (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31)).map (· + X a) := by
  simp only [Tile.Construction.Passes.Fan.Route.tailPiece,serial_pts]
  rw [show 32*(a:Int)+31 = 31+32*(a:Int) by omega,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX]
  apply List.map_congr_left
  intro q _
  rcases q with ⟨x,y,z⟩
  simp [Tile.Construction.Passes.Fan.StructuralTranslate.shiftX,X]

theorem segment_cells (p : Bool) (first : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first (a+1)) =
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)).map (· + X a) := by
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift]
  have hv : Tile.Checker.TreeStock.pos (Tile.Construction.Passes.Fan.Route.routeColumn (a+1)-31) 0
      0 =
      Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0 := by
    congr 1
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
    omega
  simp only [Tile.Checker.FiniteSingletonTrace.translateMove,hv]
  exact translate_cells _ a

theorem reset_cells (side : Fin 4) (p : Bool) (L : Nat) (hL : 0 < L) :
    cells (Dispatch.fanReset side p L) =
      (pts (Dispatch.fanReset 0 p 1)).map (· + X (L-1)) ++
      fam (List.range (L-1)).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece
          p false 1)) := by
  cases L with
  | zero => omega
  | succ m =>
    have hm : (List.range m).reverse.flatMap (fun i =>
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1))) =
        fam (List.range m).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece p
            false 1)) := by
      unfold fam
      apply Tile.Construction.Intake.DeliveryPrefixParents.flatMap_congr_mem
      intro i hi
      have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
      have hn : i+1 ≠ m+1 := by omega
      simp only [hn,decide_false]
      exact segment_cells p false i
    have hbase : pts (Dispatch.fanReset 0 p 1) =
        (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31) ++ [(31,8,5)]) ++
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true 1) := by
      simp only [Dispatch.fanReset,pts,List.map_map,Function.comp_def,List.map_append,
        List.map_flatMap,List.map_singleton,List.range_one,List.reverse_singleton,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    conv_lhs => simp only [Dispatch.fanReset,cells,List.map_map,Function.comp_def,List.map_append,
      List.map_flatMap,List.map_singleton,Nat.add_sub_cancel_right,Nat.sub_zero,
      List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,decide_true]
    change (pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(m:Int)+31)) ++
      [(32*(m:Int)+31,8,5)]) ++
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true (m+1)) ++
        (List.range m).reverse.flatMap (fun i =>
          pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1)))) = _
    rw [tail_cells,segment_cells,hm,hbase]
    simp only [List.map_append,List.map_singleton,List.append_assoc]
    have hf : ((32*(m:Int)+31,8,5):Pt) = ((31,8,5):Pt)+X m := by
      simp [X,add_comm]
    rw [hf]
    simp only [Nat.add_sub_cancel_right]

theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

/-- Exact FAN source-position projection including the actual bay head and gate. -/
theorem sourceRow_cells (root : Root) (bay : Fin 3) :
    cells (sourceRow root bay) = (fanLevel root.fanParity bay).cells
      (fanBeta root) root.fanWord.bits.length := by
  have hs (c : Fin root.fanWord.bits.length) :
      cells (Dispatch.SourcePiece.fanStation root c).moves =
      ((fanLevel root.fanParity bay).S (fanBeta root c.val)).map (· + X c.val) := by
    have ho : stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val = Tile.Checker.TreeStock.pos (32*(c.val:Int)) 0 0 :=
      Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl c.isLt
    have hc := translate_cells (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
      (root.fanStateAt c.val) (root.fanWord.bits[c.val]'c.isLt)) c.val
    have hx : cells (Dispatch.SourcePiece.fanStation root c).moves =
        (pts (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
            (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt))).map (· + X c.val) := by
      simpa only [Dispatch.SourcePiece.moves,ho,cells,List.map_map,Function.comp_def] using hc
    rw [hx,stationPts_class]
    simp only [fanLevel,fanBeta,dif_pos c.isLt]
  have hh : cells ((Dispatch.fanHead root.side root.fanParity).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) =
      pts ((Dispatch.fanHead 0 root.fanParity).take
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) := by
    simp only [cells,pts,Dispatch.fanHead,List.map_take,List.map_map,Function.comp_def]
    rfl
  simp only [sourceRow,cells,List.map_append,List.map_flatMap]
  change (List.finRange root.fanWord.bits.length).flatMap (fun c =>
      cells (Dispatch.SourcePiece.fanStation root c).moves) ++
    cells (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length) ++
    cells ((Dispatch.fanHead root.side root.fanParity).take
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) ++
    cells (Dispatch.SourcePiece.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done
        root) bay).moves = _
  simp_rw [hs]
  rw [reset_cells root.side root.fanParity _ (fanWord_pos root),hh,
    finRange_flatMap root.fanWord.bits.length
      (fun a => ((fanLevel root.fanParity bay).S (fanBeta root a)).map (· + X a))]
  simp only [LevelData.cells,fanLevel,fam,Dispatch.SourcePiece.moves,cells,List.map_singleton,
      List.append_assoc]
  rfl

end

end Tile.Construction.Passes.Fan.Consistent



end

-- source: Tile.Construction.Passes.Fan.OutApart
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext OutColumn OutExit WordVersion cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wOut)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X LevelData pairOK pair_disjoint up)

open Tile.Construction.Passes.Fan.Level (fanLevel stateClass)

open Tile.Construction.Passes.Cbp.Level (cbpLevel)

open Tile.Construction.Passes.Fan.OutLevel (fanBay couple fan_out_ok)

noncomputable section

/-- The FAN output toward bay `b` depends on the state through its class only. -/
theorem bay_output : ∀ (b : Fin 3) (s : Tile.Construction.Passes.Fan.Core.State) (bit : Bool),
    Tile.Construction.Passes.Fan.StructuralWord.bayBit b
        (Tile.Construction.Passes.Fan.StructuralMachine.output s bit) =
      fanBay b bit (stateClass s) := by
  decide +kernel

theorem fanRun_length (s : Tile.Construction.Passes.Fan.Core.State) :
    ∀ w : List Bool, (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1.length = w.length
  | [] => rfl
  | b :: w => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun, fanRun_length _ w]

theorem fanRun_get : ∀ (s : Tile.Construction.Passes.Fan.Core.State) (w : List Bool) (c : ℕ)
    (h : c < w.length)
    (h' : c < (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1.length),
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1[c]'h' =
      Tile.Construction.Passes.Fan.StructuralMachine.output
          (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).2 (w[c]'h)
  | s, [], c, h, _ => absurd h (by simp)
  | s, b :: w, 0, _, _ => by simp [Tile.Construction.Passes.Fan.StructuralWord.fanRun]
  | s, b :: w, c + 1, h, h' => by
    simp only [Tile.Construction.Passes.Fan.StructuralWord.fanRun, List.getElem_cons_succ,
        List.take_succ_cons]
    exact fanRun_get _ w c (by simpa using h) _

/-- **The OUT word read bit of column `c` is the FAN output toward `b`.** -/
theorem out_bit (ρ : Root) (b : Fin 3) (c : ℕ) (hc : c < (wOut ρ b).length)
    (hf : c < ρ.fanWord.bits.length) :
    (wOut ρ b)[c]'hc = fanBay b (ρ.fanWord.bits[c]'hf) (stateClass (ρ.fanStateAt c)) := by
  have hw : wOut ρ b = (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.map
      (Tile.Construction.Passes.Fan.StructuralWord.bayBit b) :=
    (Tile.Construction.Transport.BayWord.bayWord_bits ρ b ρ.word.anchor).symm
  have hc' : c < (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit ρ.fanWord.bits).1.length := by
    rw [fanRun_length]; exact hf
  simp only [hw, List.getElem_map]
  rw [fanRun_get _ _ c hf hc', bay_output]
  rfl

theorem ptOf_station (L c : ℕ) (hc : c < L) (side : Fin 4) (odd : Bool) (q : Position 3) :
    ptOf (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd
        L c) q) =
      ptOf q + X c := by
  rw [Tile.Construction.Passes.Delay.Cube.ptOf_translate,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords L c hc]
  simp only [ptOf, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ (tailC segC segsC headPiece sh)

theorem sh_last (q : Tile.Construction.Passes.Cbp.GridNodup.Pt) (m : ℕ) :
    q + sh (m + 1) = (q + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt)) + X m := by
  obtain ⟨x, y, z⟩ := q
  simp only [sh, X, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- A BTERM body cell of an `L`-column OUT row is a cell of the CBP level. -/
theorem body_mem (odd : Bool) (β : ℕ → Bits) (L : ℕ) (hL : 1 ≤ L)
    {q : Tile.Construction.Passes.Cbp.GridNodup.Pt}
    (hq : q ∈ Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L - 1)) :
    q ∈ (cbpLevel odd).cells β L := by
  have hl : L - 1 + 1 = L := by omega
  simp only [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells, List.mem_append,
      List.mem_map] at hq
  apply LevelData.mem_cells.mpr
  rcases hq with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | hq | ⟨c, hc, rfl⟩
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
  · refine ⟨.lst, L - 1, rfl, c + ((31, 0, 0) : Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c (L - 1)⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨c, hc, rfl⟩)
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hq
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨.nl, k, (show k + 1 < L by omega), c0 + ((31, 0, 0) :
        Tile.Construction.Passes.Cbp.GridNodup.Pt), ?_,
      sh_last c0 k⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpNL,
        Tile.Construction.Passes.Cbp.Level.retShift,
      List.mem_map]
    exact ⟨c0, hc0, rfl⟩
  · refine ⟨.fst, 0, rfl, c + sh 0, ?_, by rw [Tile.Construction.Passes.Cbp.GridNodup.X_zero,
      add_zero]⟩
    simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpFst, List.mem_map]
    exact ⟨c, hc, rfl⟩

end Bterm

theorem outBeta_dom (ρ : Root) (b : Fin 3) (c : ℕ) (d : Bits) (hd : d.2.2 = 0) (odd : Bool) :
    ∀ a, outBeta ρ b c d a ∈ (cbpLevel odd).dom := by
  intro a
  obtain ⟨d1, d2, d3⟩ := d
  simp only at hd
  subst hd
  unfold outBeta
  split_ifs
  · cases d1 <;> cases d2 <;> simp [cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpDom]
  · generalize fanBay _ _ _ = x
    cases x <;> simp [cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpDom]

/-- **Every OUT source cell of `ρ` on bay `b` is a cell of the CBP level**, for column bits that
are coupled to the FAN of `ρ`. -/
theorem out_cell_mem (ρ : Root) (b : Fin 3) (L : ℕ) (hL : 1 ≤ L)
    (hlen : (wOut ρ b).length = L) (hfan : ρ.fanWord.bits.length = L)
    (P : SourcePiece) (hk : P.context.kind = .out ρ.side (!ρ.fanParity))
    (hw : P.context.word.bits = wOut ρ b) (j : Fin 4) {m : StringMove} (hm : m ∈ P.moves j) :
    ∃ β : ℕ → Bits, (∀ a, β a ∈ (cbpLevel (!ρ.fanParity)).dom) ∧
      (∀ a, couple b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a) (β a) = true) ∧
      ptOf m.1 ∈ (cbpLevel (!ρ.fanParity)).cells β L := by
  have hcpl0 : ∀ (c : ℕ) (d : Bits) (a : ℕ), a ≠ c →
      couple b (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ a) (outBeta ρ b c d a) =
          true := by
    intro c d a ha
    simp [couple, outBeta, ha]
  cases P with
  | outStation word side odd c trace =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    have hcL : c.val < L := by rw [← hlen, ← hw]; exact c.isLt
    refine ⟨outBeta ρ b c.val (trace.row.b, trace.row.bp, 0),
      outBeta_dom ρ b c.val _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = c.val
      · rw [ha]
        have hf : c.val < ρ.fanWord.bits.length := by rw [hfan]; exact hcL
        have hcw : c.val < (wOut ρ b).length := by rw [hlen]; exact hcL
        have hb : trace.row.b = (wOut ρ b)[c.val]'hcw :=
          trace.read_eq.trans (List.getElem_of_eq hw _)
        unfold couple outBeta
        rw [if_pos rfl]
        simp only [Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_pos hf]
        rw [hb, out_bit ρ b c.val hcw hf]
        simp
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves] at hm
      obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hm
      apply LevelData.mem_cells.mpr
      refine ⟨.st, c.val, hcL, ptOf sl.1, ?_, ?_⟩
      · simp only [LevelData.part, outBeta, if_pos rfl, cbpLevel]
        rw [← Tile.Construction.Passes.Cbp.Level.slotPts_side ρ.side]
        exact List.mem_map_of_mem hsl
      · exact ptOf_station _ _ c.isLt _ _ _
  | outExtra word side odd exit =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · simp only [SourcePiece.moves, List.mem_singleton] at hm
      subst hm
      have hwl : word.bits.length = L := by rw [hw, hlen]
      have hlast : word.bits.length - 1 < word.bits.length := by omega
      apply LevelData.mem_cells.mpr
      refine ⟨.lst, L - 1, rfl, (31, 2, 0), ?_, ?_⟩
      · simp only [LevelData.part, cbpLevel, Tile.Construction.Passes.Cbp.Level.cbpLst,
          List.mem_cons, true_or]
      · rw [Tile.Construction.Passes.Delay.Cube.ptOf_translate,
          Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
        simp only [ptOf, X, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Prod.mk_add_mk, hwl]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
  | bterm word side odd exit =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.out.injEq]
        at hk
    obtain ⟨rfl, rfl⟩ := hk
    change word.bits = wOut ρ b at hw
    refine ⟨outBeta ρ b L (false, false, 0), outBeta_dom ρ b L _ rfl _, ?_, ?_⟩
    · intro a
      by_cases ha : a = L
      · rw [ha]
        have hf : ¬ L < ρ.fanWord.bits.length := by omega
        simp [couple, outBeta, Tile.Construction.Passes.Fan.Consistent.fanBeta, dif_neg hf, fanBay]
      · exact hcpl0 _ _ a ha
    · have hwl : word.bits.length = L := by rw [hw, hlen]
      simp only [SourcePiece.moves] at hm
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      apply body_mem _ _ L hL
      rw [← hwl, ← Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions]
      exact List.mem_map_of_mem hm'
  | _ => simp [SourcePiece.context] at hk

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The OUT leg of every chain: pass `0` sits at `(px L, yF - 17, 63 + bayZ b)`, unrotated. -/
theorem out_leg_place (N : ℕ) (b : Fin 3) (v : Tile.Construction.Model.Scale.Pt) :
    (legAt N b 0).place ((0 : ℕ) : ℤ) v =
      (Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz N) + v.1,
          Tile.Construction.Chain.Footprint.yF N - 17 + v.2.1,
        (63 + Tile.Construction.Passes.Fan.Core.bayZ b) + v.2.2) := by
  obtain ⟨v0, v1, v2⟩ := v
  fin_cases b <;>
    simp only [legAt, Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt,
        Tile.Construction.Passes.Out.OutgoingLegs.chainOf,
      Tile.Construction.Chain.Footprint.chain0, Tile.Construction.Chain.Footprint.chain1,
          Tile.Construction.Chain.Footprint.chain3,
      List.getD_cons_zero, Tile.Construction.Chain.RetentionHome.Leg.place,
          Tile.Construction.Model.Scale.rot, Tile.Construction.Passes.Fan.Core.bayZ,
      Fin.isValue, Nat.zero_mod, Function.iterate_zero, id_eq] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- **A FAN cell and an OUT cell at one site differ by the level step `(0, 17, bayZ b)`.** -/
theorem fan_out_site {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (b : Fin 3) (s : ℕ)
    (hs : ρ.frame.turn.val = s % 4) (q p : Position 3)
    (he : ρ.fanFrame.place q = (fr code.tiles.length ρ b s 0 0).place p) :
    ptOf q = ptOf p + up (Tile.Construction.Passes.Fan.Core.bayZ b) := by
  obtain ⟨s0, hs0, hpl⟩ := Tile.Construction.Passes.Out.OutgoingFrames.root_frame_place hanch
  have hn := Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_n hcan
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  rw [Tile.Construction.Dispatch.Cube.fanFrame_place, hpl] at he
  unfold fr at he
  rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place] at he
  have hr := Tile.Construction.Passes.Out.WindowGate.place_inj he
  have h4 : s % 4 = s0 % 4 := hs.symm.trans hs0
  have hrot : Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ)
      (ptOf p)) s =
      Tile.Construction.Model.Scale.rot ((legAt code.tiles.length b 0).place ((0 : ℕ) : ℤ) (ptOf p))
          s0 := by
    unfold Tile.Construction.Model.Scale.rot; rw [h4]
  rw [hrot] at hr
  have hl := Tile.Construction.Arm.Consistent.rot_injective s0 hr
  rw [out_leg_place] at hl
  set u : Position 3 := Tile.Checker.TreeStock.pos 0 (17 * ((ρ.content.n + 2 : ℕ) : ℤ)) 0 +
    (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9 + q) with hu
  have hu0 : u 0 = q 0 := by
    simp only [hu, Pi.add_apply, f0, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
      Pi.zero_apply]
    ring
  have hu1 : u 1 = 17 * ((ρ.content.n : ℤ) + 2) + 153 + q 1 := by
    simp only [hu, Pi.add_apply, f1, Tile.Checker.TreeStock.pos, Matrix.cons_val_one,
      Matrix.head_cons, Pi.zero_apply]
    push_cast
    ring
  have hu2 : u 2 = 63 + q 2 := by
    simp only [hu, Pi.add_apply, f2, Tile.Checker.TreeStock.pos, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
    push_cast
    ring
  have hx : -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 + u 0 =
      Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz
          code.tiles.length) + p 0 := congrArg Prod.fst hl
  have hy : -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 + u 1 =
      Tile.Construction.Chain.Footprint.yF code.tiles.length - 17 + p 1 :=
          congrArg (fun v => v.2.1) hl
  have hz : u 2 = (63 + Tile.Construction.Passes.Fan.Core.bayZ b) + p 2 :=
      congrArg (fun v => v.2.2) hl
  have hC : (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) =
      Tile.Construction.Chain.RetentionHome.Lz code.tiles.length - 2 := by
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L code.tiles.length
    simp only [Tile.Construction.Chain.RetentionHome.Lz, Tile.Construction.Model.PayloadScale.r5C]
    omega
  have hY : Tile.Construction.Chain.Footprint.yF code.tiles.length =
      -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) + 57) + 1 +
        17 * ((code.tiles.length : ℤ) + 14) := by
    simp [Tile.Construction.Chain.Footprint.yF, Tile.Construction.Chain.Footprint.Rz,
        Tile.Construction.Chain.RetentionHome.hz, Tile.Construction.Model.Scale.passRows]
  have hP : Tile.Construction.Model.Scale.px (Tile.Construction.Chain.RetentionHome.Lz
      code.tiles.length) =
      -32 * Tile.Construction.Chain.RetentionHome.Lz code.tiles.length - 17 := rfl
  rw [hu0] at hx
  rw [hu1, hn] at hy
  rw [hu2] at hz
  simp only [ptOf, up, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- **A FAN cell of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** -/
theorem fan_cell_apart {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) (q : Position 3)
    (hq : ptOf q ∈ (fanLevel ρ.fanParity bay).cells (Tile.Construction.Passes.Fan.Consistent.fanBeta
        ρ)
      ρ.fanWord.bits.length) :
    ρ.fanFrame.place q ≠ f.place a.1 := by
  intro he
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  rw [hout] at hcl
  obtain ⟨hi0, hf, hk, hw⟩ := hcl
  have hidx0 : idx = 0 := by
    revert hout hidx
    fin_cases b <;> intro hout hidx <;>
      simp only [Tile.Construction.Passes.Out.OutgoingLegs.len,
          Tile.Construction.Passes.Out.OutgoingLegs.segs, List.length_cons,
        List.length_nil] at hidx <;>
      interval_cases idx <;> simp_all [segAt, Tile.Construction.Passes.Out.OutgoingLegs.segs]
  subst hidx0 hi0
  have hL := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L code.tiles.length
  have hfan : ρ.fanWord.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [Tile.Construction.Dispatch.Cube.fanWord_length hanch]
    simp only [Tile.Construction.Model.PayloadScale.r5C]
    omega
  have hwl : (wOut ρ b).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      rw [← hw, hlen]
  obtain ⟨β', hβ', hcpl, hmem⟩ :=
    out_cell_mem ρ b _ (by omega) hwl hfan P hk hw f.turn ha
  rw [hfan] at hq
  rw [hf] at he
  have hsite := fan_out_site hanch hcan b s hs q a.1 he
  have hdis := pair_disjoint (fan_out_ok ρ.fanParity bay b)
      (Tile.Construction.Passes.Fan.Level.fanLevel_ok _ _)
    (Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _)
        (Tile.Construction.Passes.Fan.Consistent.fanBeta_dom ρ bay) hβ' hcpl
    (Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length)
  exact hdis hq (List.mem_map.mpr ⟨_, hmem, hsite.symm⟩)

/-- The FAN source cells toward `bay` form the FAN level. -/
theorem fan_move_cell (ρ : Root) (bay : Fin 3) {m}
    (hm : m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves ρ bay) :
    ∃ q : Position 3, m.1 = ρ.fanFrame.place q ∧
      ptOf q ∈ (fanLevel ρ.fanParity bay).cells (Tile.Construction.Passes.Fan.Consistent.fanBeta ρ)
        ρ.fanWord.bits.length := by
  rw [Tile.Construction.Passes.Fan.Consistent.fanMoves_eq] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  refine ⟨q.1, rfl, ?_⟩
  rw [← Tile.Construction.Passes.Fan.Consistent.sourceRow_cells]
  exact List.mem_map_of_mem (f := fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) hq

end

end Tile.Construction.Passes.Fan.OutApart



end

-- source: Tile.Construction.Intake.OwnOutgoingPreApart
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnOutgoingPreApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at)

open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Equal FAN programs have equal FAN column bits. -/
theorem fanBeta_eq {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ) :
    Tile.Construction.Passes.Fan.Consistent.fanBeta ρ =
        Tile.Construction.Passes.Fan.Consistent.fanBeta σ := by
  funext a
  unfold Tile.Construction.Passes.Fan.Consistent.fanBeta
  by_cases h : a < ρ.fanWord.bits.length
  · have h' : a < σ.fanWord.bits.length := by rw [← hpe.fanWordBits]; exact h
    rw [dif_pos h, dif_pos h', hpe.fanStateAt a, List.getElem_of_eq hpe.fanWordBits h]
  · have h' : ¬ a < σ.fanWord.bits.length := by rw [← hpe.fanWordBits]; exact h
    rw [dif_neg h, dif_neg h']

/-- **The FAN row of a root `σ` with the FAN program of `ρ` misses every OUT pass of `ρ`.** -/
theorem fan_apart_transfer_proof {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ)
    (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves σ bay, m.1 ≠ f.place a.1 := by
  intro m hm
  obtain ⟨q, hq, hc⟩ := Tile.Construction.Passes.Fan.OutApart.fan_move_cell σ bay hm
  rw [hq, ← hpe.fanFrame]
  rw [← hpe.fanParity, ← fanBeta_eq hpe, ← hpe.fanWordBits] at hc
  exact Tile.Construction.Passes.Fan.OutApart.fan_cell_apart hanch hcan bay b hs hA hout ha q hc

end Tile.Construction.Intake.OwnOutgoingPreApart



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.OwnOutgoingPreApart in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef Occurrence NativeFrame SourcePiece StringMove) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At O_at) in
open Tile.Construction.Dispatch.RootPhysicalFields (PhysicalProgramEq) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {ρ σ : Root} (hpe : PhysicalProgramEq ρ σ)
    (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn),
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves σ bay, m.1 ≠ f.place a.1 :=
  @Tile.Construction.Intake.OwnOutgoingPreApart.fan_apart_transfer_proof
end
