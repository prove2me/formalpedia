-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:27:17.310431+00:00
-- url     : https://prove2.me/submissions/9e3fcfd5-8975-4f72-b953-7ce829d5f301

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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Probe.SpellFaithful3 (macro-body dependencies)
section

namespace Tile.Construction.Probe.SpellFaithful3

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

end Tile.Construction.Probe.SpellFaithful3

end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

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

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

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

/-- The twelve heads are pairwise incomparable (66 literal prefix checks). -/
theorem tagsT_pairwise : tagsT.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeT_lt {l : LR} (hl : Shallow l) : codeT l < tagsT.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeT, tagsT]; decide)

/-- **Every shallow TDN spelling starts with the head of its constructor.** -/
theorem spellT_tag (j : Pass) (p : Bool) (l : LR) (hl : Shallow l) :
    ∃ r, (spellT j p l).toList = tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellT, tagsT, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
        Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
        Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
        Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
        Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
        Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
        Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
        Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- **Equal shallow spellings come from the same constructor.** -/
theorem codeT_eq {j j' : Pass} {p p' : Bool} {l l' : LR} (hl : Shallow l) (hl' : Shallow l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : codeT l = codeT l' := by
  obtain ⟨r, hr⟩ := spellT_tag j p l hl
  obtain ⟨r', hr'⟩ := spellT_tag j' p' l' hl'
  exact sep_of_pairwise tagsT_pairwise (codeT_lt hl) (codeT_lt hl') (hr ▸ hr' ▸ h)

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

/-- The lower-phase word separates. -/
theorem phaseWord_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **The gate launch spelling is injective in `(j, p)`**: `lo (j+1) (!p) 3` for `j < 11`,
`q6serLaunch (!p)` for the last pass; the parity letter and the numeral `j + 2` separate,
and `TDN.` against `Q6SER.` separates the two shapes. -/
theorem nextLaunch_toList_inj (j j' : Pass) (p p' : Bool)
    (h : (Tile.Construction.Passes.Tdn.Core.nextLaunch j p).toList =
      (Tile.Construction.Passes.Tdn.Core.nextLaunch j' p').toList) : j = j' ∧ p = p' := by
  cases p <;> cases p' <;>
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
    Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
    Tile.Construction.Passes.Tdn.Core.parityName] at h <;>
  by_cases hj : j.val < 11 <;> by_cases hj' : j'.val < 11 <;>
  simp only [hj, hj', dite_true, dite_false] at h <;>
  simp (disch := decide) at h ⊢ <;> exact Fin.ext (by omega)

/-- **Injectivity of the base TDN route spelling.** -/
theorem spellT_inj_base (j j' : Pass) (p p' : Bool) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : j = j' ∧ p = p' ∧ l = l' := by
  have hc := codeT_eq (shallow_of_notShear hl) (shallow_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    have hjp := nextLaunch_toList_inj j j' p p' h
    exact ⟨hjp.1, hjp.2, rfl⟩
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | ((dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.resetStart,
         Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
         Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
         Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
         Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
         Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
         Tile.Construction.Passes.Tdn.Route.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [parityName_toList_append_inj, phaseWord_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | exact ⟨h.2, h.1⟩
         | exact ⟨h.2.2, h.1, h.2.1⟩
         | simp_all)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Tdm.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdm.StationRef (spellM spellBaseM)

open Tile.Construction.Family.FOrientCore (Functional)

theorem phi_digits (n : ℕ) : (Nat.toDigits 10 n).map phi = Nat.toDigits 10 n := by
  have h : ∀ c ∈ Nat.toDigits 10 n, phi c = c := by
    intro c hc
    have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c hc
    unfold phi
    split_ifs with hm
    · subst hm; exact absurd hd (by decide)
    · rfl
  exact (List.map_congr_left h).trans (List.map_id' _)

theorem phi_bit (v : Bool) :
    (if v = true then "1" else "0").toList.map phi = (if v = true then "1" else "0").toList := by
  cases v <;> decide

theorem phi_store (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList.map phi =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem phi_inout (o : Bool) :
    (if o = true then "out" else "in").toList.map phi =
        (if o = true then "out" else "in").toList := by
  cases o <;> decide

theorem pass_lt (x : Pass) : x.val < 11 := by omega

theorem phi_lo (jm : Pass) (μ : Mode) (p b : Bool) (nxt : Bool) (n : ℕ) :
    (spellM jm μ p b (.lo nxt n)).toList.map phi =
      (spellN (castP jm) p b (.lo nxt n)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

end Tile.Construction.Passes.Tdm.SpellInj



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem modeStr_len (μ : Mode) : (modeStr μ).toList.length = 2 := by
  cases μ <;> decide

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Passes.Tdm.RouteDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr phi_digits pass_lt)

open Tile.Construction.Passes.Tdm.LabelDir (modeStr_len)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow rsplit_comma)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT codeT_lt tagsT_pairwise sep_of_pairwise shallow_of_notShear)

open Tile.Construction.Family.FOrientCore (Functional)

theorem phi_resetStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .resetStart).toList.map phi =
      (spellT (castP j) p .resetStart).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_tailEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.tailEdge i)).toList.map phi =
      (spellT (castP j) p (.tailEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_tailFork (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .tailFork).toList.map phi =
      (spellT (castP j) p .tailFork).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_lowerStart (j : Pass) (μ : Mode) (p f : Bool) :
    (spellTM j μ p (.lowerStart f)).toList.map phi =
      (spellT (castP j) p (.lowerStart f)).toList ++
        (modeStr μ).toList := by
  cases f <;> ((
                  (
                      dsimp only [
                        spellTM, spellT, modeStr,
                        Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                        Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
                        Tile.Construction.Passes.Tdm.Core.modeSpell,
                        Tile.Construction.Passes.Tdm.Core.parityName,
                        Tile.Construction.Passes.Tdn.Core.resetStart,
                        Tile.Construction.Passes.Tdn.Core.keyName,
                        Tile.Construction.Passes.Tdn.Core.parityName,
                        Tile.Construction.Passes.Tdn.Route.tailEdge,
                        Tile.Construction.Passes.Tdn.Route.tailFork,
                        Tile.Construction.Passes.Tdn.Route.lowerStart,
                        Tile.Construction.Passes.Tdn.Route.lowerEdge,
                        Tile.Construction.Passes.Tdn.Route.westIn,
                        Tile.Construction.Passes.Tdn.Route.westEdge,
                        Tile.Construction.Passes.Tdn.Route.westArrive,
                        Tile.Construction.Passes.Tdn.Route.upperStart,
                        Tile.Construction.Passes.Tdn.Route.headEdge,
                        Tile.Construction.Passes.Tdn.Route.routeLabel,
                        Tile.Construction.Passes.Tdn.Route.keyed,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                        castP]
                      cases p <;> cases μ <;>
                        simp [phi, phi_digits, pass_lt])))

theorem phi_lowerEdge (j : Pass) (μ : Mode) (p f : Bool) (i : ℕ) :
    (spellTM j μ p (.lowerEdge f i)).toList.map phi =
      (spellT (castP j) p (.lowerEdge f i)).toList ++
        (modeStr μ).toList := by
  cases f <;> ((
                  (
                      dsimp only [
                        spellTM, spellT, modeStr,
                        Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                        Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                        Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
                        Tile.Construction.Passes.Tdm.Core.modeSpell,
                        Tile.Construction.Passes.Tdm.Core.parityName,
                        Tile.Construction.Passes.Tdn.Core.resetStart,
                        Tile.Construction.Passes.Tdn.Core.keyName,
                        Tile.Construction.Passes.Tdn.Core.parityName,
                        Tile.Construction.Passes.Tdn.Route.tailEdge,
                        Tile.Construction.Passes.Tdn.Route.tailFork,
                        Tile.Construction.Passes.Tdn.Route.lowerStart,
                        Tile.Construction.Passes.Tdn.Route.lowerEdge,
                        Tile.Construction.Passes.Tdn.Route.westIn,
                        Tile.Construction.Passes.Tdn.Route.westEdge,
                        Tile.Construction.Passes.Tdn.Route.westArrive,
                        Tile.Construction.Passes.Tdn.Route.upperStart,
                        Tile.Construction.Passes.Tdn.Route.headEdge,
                        Tile.Construction.Passes.Tdn.Route.routeLabel,
                        Tile.Construction.Passes.Tdn.Route.keyed,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
                        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                        castP]
                      cases p <;> cases μ <;>
                        simp [phi, phi_digits, pass_lt])))

theorem phi_westIn (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westIn).toList.map phi =
      (spellT (castP j) p .westIn).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_westEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.westEdge i)).toList.map phi =
      (spellT (castP j) p (.westEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_westArrive (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westArrive).toList.map phi =
      (spellT (castP j) p .westArrive).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_upperStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .upperStart).toList.map phi =
      (spellT (castP j) p .upperStart).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

theorem phi_headEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.headEdge i)).toList.map phi =
      (spellT (castP j) p (.headEdge i)).toList ++
        (modeStr μ).toList := by
  ((
      (
          dsimp only [
            spellTM, spellT, modeStr,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Passes.Tdm.Core.parityName,
            Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Core.parityName,
            Tile.Construction.Passes.Tdn.Route.tailEdge,
            Tile.Construction.Passes.Tdn.Route.tailFork,
            Tile.Construction.Passes.Tdn.Route.lowerStart,
            Tile.Construction.Passes.Tdn.Route.lowerEdge,
            Tile.Construction.Passes.Tdn.Route.westIn,
            Tile.Construction.Passes.Tdn.Route.westEdge,
            Tile.Construction.Passes.Tdn.Route.westArrive,
            Tile.Construction.Passes.Tdn.Route.upperStart,
            Tile.Construction.Passes.Tdn.Route.headEdge,
            Tile.Construction.Passes.Tdn.Route.routeLabel,
            Tile.Construction.Passes.Tdn.Route.keyed,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            castP]
          cases p <;> cases μ <;>
            simp [phi, phi_digits, pass_lt])))

/-- Only the first two TDM gates launch another TDM pass. -/
theorem phi_launch (j : Pass) (μ : Mode) (p : Bool)
    (hj : j.val < 2) :
    (spellTM j μ p .launch).toList.map phi =
      (spellT (castP j) p .launch).toList ++
        (modeStr μ).toList := by
  have hN : (castP j).val < 11 := pass_lt j
  dsimp only [
    spellTM, spellT,
    Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch,
    Tile.Construction.Passes.Tdn.Core.nextLaunch]
  simp only [hj, hN, dite_true]
  exact Tile.Construction.Passes.Tdm.SpellInj.phi_lo
    (⟨j.val + 1, by omega⟩ : Pass) μ (!p) false false 3

/-- The guard excludes the exceptional launch only from this helper. -/
theorem phi_spellTM (j : Pass) (μ : Mode) (p : Bool) (l : LR)
    (hl : NotShear l) (hj : l = .launch → j.val < 2) :
    (spellTM j μ p l).toList.map phi =
      (spellT (castP j) p l).toList ++ (modeStr μ).toList := by
  cases l with
  | resetStart => exact phi_resetStart j μ p
  | tailEdge i => exact phi_tailEdge j μ p i
  | tailFork => exact phi_tailFork j μ p
  | lowerStart f => exact phi_lowerStart j μ p f
  | lowerEdge f i => exact phi_lowerEdge j μ p f i
  | westIn => exact phi_westIn j μ p
  | westEdge i => exact phi_westEdge j μ p i
  | westArrive => exact phi_westArrive j μ p
  | upperStart => exact phi_upperStart j μ p
  | headEdge i => exact phi_headEdge j μ p i
  | launch => exact phi_launch j μ p (hj rfl)
  | shear l k => exact hl.elim
  | missing => exact hl.elim

theorem spellTM_tag (j : Pass) (μ : Mode) (p : Bool)
    (l : LR) (hl : Shallow l) :
    ∃ r, (spellTM j μ p l).toList =
      tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l with
  | launch =>
      dsimp only [spellTM, tagsT, codeT,
        Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
      split <;>
        dsimp only [Tile.Construction.Passes.Tdm.North.lo,
          Tile.Construction.Passes.Tdm.North.localLab, Tile.Construction.Passes.Tdm.North.baseLab,
          Tile.Construction.Passes.Tdm.North.rawLab, Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
          Tile.Construction.Passes.Delay.NorthSpelling.northBase,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;>
        simp <;> exact ⟨_, rfl⟩
  | _ =>
      first
        | exact absurd hl id
        | (dsimp only [spellTM, tagsT, codeT,
            Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
            Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.Core.modeSpell,
            Tile.Construction.Family.F0Tdm.shearSpelling,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
           simp <;> exact ⟨_, rfl⟩)

/-- Equal shallow spellings determine the same constructor. -/
theorem codeTM_eq {j j' : Pass} {μ μ' : Mode} {p p' : Bool}
    {l l' : LR} (hl : Shallow l) (hl' : Shallow l')
    (h : (spellTM j μ p l).toList =
      (spellTM j' μ' p' l').toList) :
    codeT l = codeT l' := by
  obtain ⟨r, hr⟩ := spellTM_tag j μ p l hl
  obtain ⟨r', hr'⟩ := spellTM_tag j' μ' p' l' hl'
  exact sep_of_pairwise tagsT_pairwise
    (codeT_lt hl) (codeT_lt hl') (hr ▸ hr' ▸ h)

/-- Launch/launch is reflexive, including the TDM.3 DELAY launch. -/
theorem spellTM_inj_base
    (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : NotShear l) (hl' : NotShear l')
    (h : (spellTM j μ p l).toList =
      (spellTM j' μ' p' l').toList) :
    l = l' := by
  have hc := codeTM_eq
    (shallow_of_notShear hl) (shallow_of_notShear hl') h
  by_cases hlaunch : l = .launch
  · subst l
    cases l' <;> first
      | rfl
      | (dsimp only [codeT] at hc; omega)
  have hlaunch' : l' ≠ .launch := by
    intro he
    subst l'
    cases l <;> first
      | exact hlaunch rfl
      | (dsimp only [codeT] at hc; omega)
  have h1 := congrArg (List.map phi) h
  rw [
    phi_spellTM j μ p l hl (fun he => (hlaunch he).elim),
    phi_spellTM j' μ' p' l' hl' (fun he => (hlaunch' he).elim)]
      at h1
  obtain ⟨h2, -⟩ := List.append_inj' h1
    ((modeStr_len μ).trans (modeStr_len μ').symm)
  exact (Tile.Construction.Passes.Delay.SpellFaithful2.spellT_inj_base
    (castP j) (castP j') p p' l l' hl hl' h2).2.2

theorem shearTM_toList (j : Pass) (μ : Mode) (p : Bool)
    (l : LR) (k : ℕ) :
    (spellTM j μ p (.shear l k)).toList =
      "c43-r1-shear[tdm,".toList ++
        ((spellTM j μ p l).toList ++
          ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
  simp

/-- Independently quantified source contexts; only LR equality is concluded. -/
theorem spellTM_inj_proof
    (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (h : spellTM j μ p l = spellTM j' μ' p' l') :
    l = l' := by
  have h' := congrArg String.toList h
  have hc := codeTM_eq hl hl' h'
  rcases l with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | exact spellTM_inj_base j j' μ μ' p p' _ _
        trivial trivial h'
    | (
        rw [shearTM_toList, shearTM_toList] at h'
        have h2 := (List.append_cancel_left_eq _ _ _).mp h'
        obtain ⟨hab, rfl⟩ := rsplit_comma i k h2
        have hab' := spellTM_inj_base
          j j' μ μ' p p' a b hl hl' hab
        cases hab'
        rfl)

end Tile.Construction.Passes.Tdm.RouteDir



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.RouteDir in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Tdm.Core (Pass Mode) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr) in
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow) in
open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT) in
open Tile.Construction.Family.FOrientCore (Functional) in
theorem solution :
    ∀ (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (h : spellTM j μ p l = spellTM j' μ' p' l'),
    l = l' :=
  @Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj_proof
end
