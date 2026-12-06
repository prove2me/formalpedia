-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.FieldGrammar.internal_eq_dly_lo3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:34:24.314183+00:00
-- url     : https://prove2.me/submissions/37c619fb-d10b-46c3-8e75-5027a5fd14ed

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Definitions.hex_9c.hex_c7.Def_Tile_Construction_Passes_Delay_Census0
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
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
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
import Lean.Elab.Tactic.Omega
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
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
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

theorem loHead_eq_chars : loHead = String.ofList loChars := rfl

theorem LoApart.append {s : String} (h : LoApart s) (tail : String) :
    LoApart (s ++ tail) := by
  obtain ⟨pc, hc, hp⟩ := h
  refine ⟨pc, hc, hp.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem loApart_of_chars (s : String) (pc : List Char)
    (hs : s = String.ofList pc) (hc : LoApartC pc) : LoApart s := by
  subst hs
  refine ⟨pc, hc, ?_⟩
  rw [String.toList_ofList]

theorem LoApart.ne {s : String} (h : LoApart s) (tail : String) :
    s ≠ loHead ++ tail := by
  obtain ⟨pc, hc, hp⟩ := h
  intro he
  rw [he, loHead_eq_chars, String.toList_append, String.toList_ofList] at hp
  have hq : loChars <+: loChars ++ tail.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h | h
  · exact hc.1 h
  · exact hc.2 h

theorem north_lo_or_apart (μ : Mode) (a : NorthPort) :
    (∃ p s n, a = .lo p s n) ∨
      LoApart (Tile.Construction.Passes.Delay.NorthSpelling.spell μ a) := by
  cases a
  case lo p s n => exact Or.inl ⟨p, s, n, rfl⟩
  all_goals
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    ((
        
            (try simp only [← String.append_assoc, String.reduceAppend]
             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.FieldGrammar Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.WestSpelling Tile.Construction.Passes.Delay.FrameExclusion in (
                      exact Tile.Construction.Passes.Delay.FieldGrammar.loApart_of_chars _ _ String.ofList_toList.symm
                          (by decide +kernel))) | apply LoApart.append))))

theorem internal_lo_or_apart {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) :
    (∃ μ p s n, g = .north μ (.lo p s n)) ∨
      LoApart (Tile.Construction.Passes.Delay.Spelling.spell g) := by
  cases hq with
  | north μ a =>
    rcases north_lo_or_apart μ a with ⟨p, s, n, rfl⟩ | ha
    · exact Or.inl ⟨μ, p, s, n, rfl⟩
    · exact Or.inr ha
  | guide μ p s a =>
    apply Or.inr
    cases a <;>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> ((
                                                                             
                                                                                 (try simp only [← String.append_assoc, String.reduceAppend]
                                                                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.FieldGrammar Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.WestSpelling Tile.Construction.Passes.Delay.FrameExclusion in (
                                                                                           exact Tile.Construction.Passes.Delay.FieldGrammar.loApart_of_chars _ _ String.ofList_toList.symm
                                                                                               (by decide +kernel))) | apply LoApart.append))))
  | resetStart μ p token =>
    apply Or.inr
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    ((
        
            (try simp only [← String.append_assoc, String.reduceAppend]
             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.FieldGrammar Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.WestSpelling Tile.Construction.Passes.Delay.FrameExclusion in (
                      exact Tile.Construction.Passes.Delay.FieldGrammar.loApart_of_chars _ _ String.ofList_toList.symm
                          (by decide +kernel))) | apply LoApart.append))))
  | west w =>
    apply Or.inr
    rcases w with ⟨μ, p, k, a⟩
    cases a <;>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> ((
                                                                       
                                                                           (try simp only [← String.append_assoc, String.reduceAppend]
                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.FieldGrammar Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.WestSpelling Tile.Construction.Passes.Delay.FrameExclusion in (
                                                                                     exact Tile.Construction.Passes.Delay.FieldGrammar.loApart_of_chars _ _ String.ofList_toList.symm
                                                                                         (by decide +kernel))) | apply LoApart.append))))
  | route μ p k a =>
    apply Or.inr
    cases a <;>
      dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
        Tile.Construction.Passes.Delay.Spelling.routePortSpell] <;> ((
                                                                        
                                                                            (try simp only [← String.append_assoc, String.reduceAppend]
                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.FieldGrammar Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.WestSpelling Tile.Construction.Passes.Delay.FrameExclusion in (
                                                                                      exact Tile.Construction.Passes.Delay.FieldGrammar.loApart_of_chars _ _ String.ofList_toList.symm
                                                                                          (by decide +kernel))) | apply LoApart.append))))

theorem internal_eq_loHead {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (tail : String)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = loHead ++ tail) :
    ∃ μ p s n, g = .north μ (.lo p s n) := by
  rcases internal_lo_or_apart hq with hg | ha
  · exact hg
  · exact False.elim (ha.ne tail h)

theorem final_nat_field_inj (a b : String) (m n : Nat)
    (h : a ++ "," ++ toString m = b ++ "," ++ toString n) : m = n := by
  have hr := congrArg (fun x : String => x.toList.reverse) h
  simp only [String.toList_append, List.reverse_append,
    List.append_assoc] at hr
  change (Nat.repr m).toList.reverse ++ ',' :: a.toList.reverse =
    (Nat.repr n).toList.reverse ++ ',' :: b.toList.reverse at hr
  have hm0 : ',' ∉ (Nat.repr m).toList :=
    Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent m ',' (by decide)
  have hm : ',' ∉ (Nat.repr m).toList.reverse := by
    simpa only [List.mem_reverse] using hm0
  have hn0 : ',' ∉ (Nat.repr n).toList :=
    Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent n ',' (by decide)
  have hn : ',' ∉ (Nat.repr n).toList.reverse := by
    simpa only [List.mem_reverse] using hn0
  obtain ⟨hnum, _⟩ := Tile.Construction.Passes.Delay.SpellingFields.list_separator_inj ','
    (Nat.repr m).toList.reverse a.toList.reverse
    (Nat.repr n).toList.reverse b.toList.reverse hm hn hr
  exact Nat.repr_injective
    (String.toList_injective (List.reverse_injective hnum))

theorem lo_index_of_spell_eq
    (mu nu : Mode) (p q : Parity) (s t : DState) (n m : Nat)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p s n) =
      Tile.Construction.Passes.Delay.NorthSpelling.spell nu (.lo q t m)) : n = m := by
  have hlen : (modeSpell mu).toList.length = (modeSpell nu).toList.length := by
    cases mu <;> cases nu <;> decide
  have hmode :
      (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p s n) ++ "~") ++ modeSpell mu =
      (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo q t m) ++ "~") ++
          modeSpell nu := by
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell] at h
    simpa only [String.append_assoc] using h
  obtain ⟨hbody, _⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p s n) ++ "~") (modeSpell mu)
    (Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo q t m) ++ "~") (modeSpell nu)
    hlen hmode
  have hp : Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo p s n) =
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell (.lo q t m) :=
    (String.append_left_inj "~").mp hbody
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase] at hp
  apply final_nat_field_inj
    ("lo[" ++ paritySpell p ++ "," ++ sourceStateName p s)
    ("lo[" ++ paritySpell q ++ "," ++ sourceStateName q t) n m
  apply (String.append_left_inj "]").mp
  apply (String.append_right_inj "c43-r1-north[north17[base,").mp
  apply (String.append_left_inj "]]").mp
  simpa only [String.append_assoc] using hp

theorem dly_lo_head (mu : Mode) (p : Parity) (s : DState) (n : Nat) :
    ∃ tail : String,
      Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p s n) = loHead ++ tail := by
  refine ⟨paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
    toString n ++ "]" ++ "]]" ++ "~" ++ modeSpell mu, ?_⟩
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase, loHead]
  simp only [← String.append_assoc, String.reduceAppend]

/-- Recover precisely the LO3 property consumed by the exemption.
No claim about the queried state's identity is needed. -/
theorem internal_eq_dly_lo3_proof {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (mu : Mode) (p : Parity) (s : DState)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g =
      Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p s 3)) :
    Tile.Construction.Passes.Delay.Census0.IsLo3 g := by
  obtain ⟨tail, ht⟩ := dly_lo_head mu p s 3
  obtain ⟨nu, q, t, n, rfl⟩ := internal_eq_loHead hq tail (h.trans ht)
  have hn := lo_index_of_spell_eq nu mu q p t s n 3 h
  subst n
  exact ⟨nu, q, t, rfl⟩

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.FieldGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell) in
open Tile.Construction.Passes.Delay.FrameExclusion in
theorem solution :
    ∀ {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (mu : Mode) (p : Parity) (s : DState)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g =
      Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p s 3)),
    Tile.Construction.Passes.Delay.Census0.IsLo3 g :=
  @Tile.Construction.Passes.Delay.FieldGrammar.internal_eq_dly_lo3_proof
end
