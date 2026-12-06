-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:30:03.919526+00:00
-- url     : https://prove2.me/submissions/8ff24ccc-c22f-42af-bb7e-504ece346d74

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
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
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Definitions.hex_cb.hex_33.Def_Tile_Construction_Passes_Tdn_RouteJ

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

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

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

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

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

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

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem name_avoid (n : StateName) : ∀ ch ∈ (renderStateName n).toList, ¬ Delim ch := by
  intro ch hch hd
  rcases n with i | _ | k
  · simp only [renderStateName, String.toList_append, List.mem_append] at hch
    rcases hch with h | h
    · have : ("LFT1.q".toList.all fun c => c != ',' && c != ']') = true := by decide
      have := List.all_eq_true.mp this ch h
      rcases hd with rfl | rfl <;> simp at this
    · have hdig := digits_isDigit i ch (by simpa using h)
      rcases hd with rfl | rfl <;> simp at hdig
  · have : ((renderStateName .header).toList.all fun c => c != ',' && c != ']') = true := by decide
    have := List.all_eq_true.mp this ch hch
    rcases hd with rfl | rfl <;> simp at this
  · have hall : ∀ k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey,
        ((renderStateName (.final k)).toList.all fun c => c != ',' && c != ']') = true := by
      intro k; cases k <;> decide
    have := List.all_eq_true.mp (hall k) ch hch
    rcases hd with rfl | rfl <;> simp at this

theorem renderStateName_inj {n n' : StateName}
    (h : (renderStateName n).toList = (renderStateName n').toList) : n = n' := by
  rcases n with i | _ | k <;> rcases n' with j | _ | k' <;>
  (try cases k) <;> (try cases k') <;>
  simp [renderStateName, renderFinalKey] at h ⊢ <;> omega

/-- **Names split at a delimiter** (from the name codebook). -/
theorem name_split (hN : LiftNameCodebook) (x x' : State) (c c' : Char) (r r' : List Char)
    (hc : c = ',' ∨ c = ']') (hc' : c' = ',' ∨ c' = ']') :
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList ++ c :: r =
      (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x').toList ++ c' :: r' ↔
        x = x' ∧ c = c' ∧ r = r' := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rw [split_avoid Delim (name_avoid _) (name_avoid _) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨hN (renderStateName_inj h), h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

theorem name_head (x : State) : ∃ rest,
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

/-- **The reset tokens are injective** (from both codebooks). -/
theorem resetToken_inj (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (x x' : State) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell x).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell x').toList ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := name_head x
    obtain ⟨r', hr'⟩ := name_head x'
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell at h
    cases hk : finalKey x with
    | none =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            simp only [String.toList_append, List.append_cancel_left_eq] at h
            exact hN (renderStateName_inj h)
        | some k' => rw [hk, hk'] at h; cases k' <;> simp [hr] at h
    | some k =>
        cases hk' : finalKey x' with
        | none => rw [hk, hk'] at h; cases k <;> simp [hr'] at h
        | some k' =>
            rw [hk, hk'] at h
            cases k <;> cases k' <;> simp at h <;>
              exact hF x x' (by rw [hk, hk']) (by rw [hk]; rfl)
  · rintro rfl; rfl

@[simp] theorem parity_split (p p' : Tile.Construction.Passes.Lift.Lift1J.Parity) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> simp [Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell]

@[simp] theorem bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell b).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell]

@[simp] theorem bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell b).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell]

theorem stationTags_pairwise :
    stationTags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide +kernel

theorem codeG_lt {a : GLab} (ha : CanonB a = true) (hs : NS a = true) :
    codeG a < stationTags.length := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | (dsimp only [codeG, stationTags]; decide)

/-- Every canonical non-shear LIFT station spelling starts with the head of its constructor. -/
theorem spellG_head (a : GLab) (ha : CanonB a = true) (hs : NS a = true) :
    ∃ r, (spellG a).toList = stationTags[codeG a]'(codeG_lt ha hs) ++ r := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [spellG, spellC, spellW, baseL, codeG, stationTags, Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase, Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell, Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]) <;> simp <;> exact ⟨_, rfl⟩)

theorem codeG_eq {a a' : GLab} (ha : CanonB a = true) (ha' : CanonB a' = true)
    (hs : NS a = true) (hs' : NS a' = true) (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a ha hs
  obtain ⟨r', hr'⟩ := spellG_head a' ha' hs'
  exact sep_of_pairwise stationTags_pairwise (codeG_lt ha hs) (codeG_lt ha' hs') (hr ▸ hr' ▸ h)

/-- **The one inversion**: a canonical non-shear LIFT label is rebuilt from its code and its
fields (one case split, no spelling). -/
theorem decompG (a : GLab) (ha : CanonB a = true) (hs : NS a = true) :
    a = buildG (codeG a) (fieldsG a) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | rfl

/-- The store edge names separate. -/
theorem storeEdgeSpell_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r = (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction words separate. -/
theorem outIn_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- The store edge names separate (whole word). -/
theorem storeEdgeSpell_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList = (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction words separate (whole word). -/
theorem outIn_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

/-- **Injectivity of the station spelling on canonical non-shear labels.**  Equal spellings have
equal heads, so `a'` is rebuilt from the code of `a` (`decompG`); then one case split on `a`
compares the fields. -/
theorem spellG_inj_base (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (a a' : GLab)
    (ha : CanonB a = true) (ha' : CanonB a' = true) (hs : NS a = true) (hs' : NS a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hc := codeG_eq ha ha' hs hs' h
  have hd := decompG a' ha' hs'
  rw [← hc] at hd
  clear hc
  generalize fieldsG a' = F at hd
  subst hd
  obtain ⟨p', x', b', n', e', bit', se', gi'⟩ := F
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [codeG, buildG, CanonB, NS, privBase, isCur] at h ha' hs' ⊢) <;>
     (simp only [spellG, spellC, spellW, baseL] at h) <;>
     ((dsimp only [spellG, spellC, spellW, baseL, Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell, Tile.Construction.Passes.Lift.Lft1Spelling.northBase, Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell, Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell, Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName] at h ⊢) <;> simp (disch := decide) [name_split hN, resetToken_inj hN hF, storeEdgeSpell_toList_append_inj, outIn_toList_append_inj, storeEdgeSpell_toList_inj, outIn_toList_inj] at h ⊢ <;>
       (try simp_all [Fin.ext_iff]) <;> (try omega) <;> tauto))

theorem shear_form {a : GLab} (hs : NS a = false) :
    ∃ p s b l k, a = .prv p s b (.shear l k) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · simp [NS] at hs
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | (simp [NS] at hs; done) | exact ⟨p, s, b, l, k, rfl⟩

theorem shear_toList (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (k : ℕ) : (spellG (.prv p s b (.shear l k))).toList =
      "c43-r1-shear[lft,".toList ++ ((spellG (.prv p s b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  (dsimp only [spellG, spellC, spellW, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at ⊢) <;> simp []

/-- A non-shear canonical label is not spelled like a shear label. -/
theorem shear_ne (a : GLab) (ha : CanonB a = true) (hs : NS a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[lft,".toList ++ rest := by
  intro h
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ |
    ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonB, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [NS] at hs) <;> simp [] at hs; done)
  | ((dsimp only [spellG, spellC, spellW, baseL, Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell, Tile.Construction.Passes.Lift.Lft1Spelling.northBase, Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell, Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell] at h) <;> simp [] at h)

/-- **The LIFT_1 station spelling is injective on the canonical labels** (from the two table
codebooks). -/
theorem spellG_inj_proof (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (a a' : GLab)
    (ha : CanonB a = true) (ha' : CanonB a' = true) (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NS a <;> cases hs' : NS a'
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs
    obtain ⟨p', s', b', l', k', rfl⟩ := shear_form hs'
    rw [shear_toList, shear_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k' h2
    have hl : privBase l = true := by simpa [CanonB] using ha
    have hl' : privBase l' = true := by simpa [CanonB] using ha'
    have hc : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL),
        privBase l = true → CanonB (.prv p s b l) = true ∧ NS (.prv p s b l) = true := by
      intro p s b l hl
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonB, NS, privBase]
    have := spellG_inj_base hN hF _ _ (hc p s b l hl).1 (hc p' s' b' l' hl').1 (hc p s b l hl).2
      (hc p' s' b' l' hl').2 hab
    cases this
    rfl
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs
    rw [shear_toList] at h'
    exact absurd h'.symm (shear_ne a' ha' hs' _)
  · obtain ⟨p, s, b, l, k, rfl⟩ := shear_form hs'
    rw [shear_toList] at h'
    exact absurd h' (shear_ne a ha hs _)
  · exact spellG_inj_base hN hF a a' ha ha' hs hs' h'

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.SpellFaithful2 in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Lift.SpellFaithful in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR) in
open Tile.Construction.Passes.Lift.Lift1J (relabel) in
open Tile.Construction.Passes.Tdn.Core (Pass keyName) in
open Tile.Construction.Family.SelectKeyedRoute (Port) in
open Tile.Construction.Travel.J (portSpell spellRL portRL) in
open Tile.Construction.Passes.Lift.Lift1J (relabel) in
open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName) in
open Tile.Construction.Passes.Lift.Lift1J (relabel) in
open Tile.Construction.Native.QT (rhoPow) in
open Tile.Construction.Family.FrameAction (dirPerm) in
open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur) in
open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey) in
theorem solution :
    ∀ (hN : LiftNameCodebook) (hF : LiftFinalCodebook) (a a' : GLab)
    (ha : CanonB a = true) (ha' : CanonB a' = true) (h : spellG a = spellG a'),
    a = a' :=
  @Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj_proof
end
