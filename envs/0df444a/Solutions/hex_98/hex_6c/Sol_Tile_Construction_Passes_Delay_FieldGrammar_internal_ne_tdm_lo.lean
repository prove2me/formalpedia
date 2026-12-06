-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.FieldGrammar.internal_ne_tdm_lo
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:26:33.539234+00:00
-- url     : https://prove2.me/submissions/8ceffe97-4fc6-4f4f-8a79-daf44854404a

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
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
import Init.Core
import Init.Data.Char.Basic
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Infix
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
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

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

end Tile.Construction.Passes.Delay.DepositTravelQueries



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

theorem firstChar_ne (c d : Char) (hcd : c ≠ d) (a b : String) :
    String.singleton c ++ a ≠ String.singleton d ++ b := by
  intro h
  have hp := (Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (String.singleton c) a (String.singleton d) b
    (by simp only [String.toList_singleton, List.length_singleton]) h).1
  have hh : [c] = [d] := by
    simpa only [String.toList_singleton] using congrArg String.toList hp
  exact hcd (List.cons.inj hh).1

theorem fixedPrefix_ne (a b x y : String)
    (hlen : a.toList.length = b.toList.length) (hxy : x ≠ y) :
    a ++ x ≠ b ++ y := by
  intro h
  exact hxy
    (Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj a x b y hlen h).2

theorem state_head (s : DState) :
    ∃ tail : String, stateName s = String.singleton 'D' ++ tail := by
  cases hv : s.val with
  | idle phase =>
    refine ⟨"LY.I" ++ toString phase.val, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val)
        (show "DLY.I" = String.singleton 'D' ++ "LY.I" from rfl)
  | output phase first held seen =>
    refine ⟨"LY.O" ++ toString phase.val ++ (if first then "F" else "") ++
      "p" ++ bitName held ++ "s" ++ bitName seen, ?_⟩
    simpa only [stateName, hv, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase.val ++
        (if first then "F" else "") ++ "p" ++ bitName held ++ "s" ++ bitName seen)
        (show "DLY.O" = String.singleton 'D' ++ "LY.O" from rfl)

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

theorem reset_head (token : ResetToken) :
    (∃ tail : String, Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token =
      String.singleton 'D' ++ tail) ∨
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token =
      "INVALID-DORMANT-STATE" := by
  cases token with
  | live k => exact Or.inl (key_head k)
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle phase =>
      exact Or.inr (by
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv])
    | output phase first held seen =>
      cases seen with
      | true =>
        exact Or.inr (by
          simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv])
      | false =>
        cases held with
        | true =>
          apply Or.inl
          refine ⟨"LYdormantFZ", ?_⟩
          simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
            hv, ↓reduceIte] using
            (show "DLYdormantFZ" =
              String.singleton 'D' ++ "LYdormantFZ" from rfl)
        | false =>
          apply Or.inl
          refine ⟨"LYdormant" ++ toString phase.val ++
            (if first then "F" else ""), ?_⟩
          simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell, hv,
            Bool.false_eq_true, ↓reduceIte, String.append_assoc] using
            congrArg (fun x : String => x ++ toString phase.val ++
              (if first then "F" else ""))
              (show "DLYdormant" =
                String.singleton 'D' ++ "LYdormant" from rfl)

theorem stateField_ne (s : DState) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    stateName s ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := state_head s
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem keyField_ne (k : DKey) (c : Char) (hc : 'D' ≠ c)
    (u v : String) :
    keySpell k ++ u ≠ String.singleton c ++ v := by
  obtain ⟨tail, ht⟩ := key_head k
  rw [ht, String.append_assoc]
  exact firstChar_ne 'D' c hc (tail ++ u) v

theorem resetField_ne (token : ResetToken) (c : Char)
    (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token ++ u ≠
      String.singleton c ++ v := by
  rcases reset_head token with ⟨tail, ht⟩ | ht
  · rw [ht, String.append_assoc]
    exact firstChar_ne 'D' c hD (tail ++ u) v
  · rw [ht, show "INVALID-DORMANT-STATE" =
      String.singleton 'I' ++ "NVALID-DORMANT-STATE" from rfl,
      String.append_assoc]
    exact firstChar_ne 'I' c hI ("NVALID-DORMANT-STATE" ++ u) v

/-- Character-level helper for the public source-field lemma. A source DELAY state/key/reset field
cannot agree with a foreign field beginning outside D/I, after arbitrary equal-width prefixes
and before arbitrary suffixes. The I alternative preserves the actual raw
dormant-token fallback; no StockLabel assumption is hidden here. -/
theorem structuralField_ne (field : InternalField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (c : Char) (hD : 'D' ≠ c) (hI : 'I' ≠ c) (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ String.singleton c ++ v := by
  have hfield : fieldSpell field ++ u ≠ String.singleton c ++ v := by
    rcases field with s | (k | token)
    · exact stateField_ne s c hD u v
    · exact keyField_ne k c hD u v
    · exact resetField_ne token c hD hI u v
  simpa only [String.append_assoc] using
    fixedPrefix_ne a b _ _ hlen hfield

theorem sourceStateName_eq (p : Parity) (s : DState) :
    sourceStateName p s = paritySpell p ++ ":k" ++ stateName s := by
  cases p <;> rfl

theorem parity_length (p : Parity) :
    (paritySpell p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_parity_length (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    (Tile.Construction.Passes.Tdm.Core.parityName p).toList.length = 1 := by
  cases p <;> rfl

theorem tdm_pass_head (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    Tile.Construction.Passes.Tdm.Core.passName j =
      String.singleton 'T' ++ ("DM." ++ toString (j.val + 1)) := by
  simpa only [Tile.Construction.Passes.Tdm.Core.passName, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM." = String.singleton 'T' ++ "DM." from rfl)

/-- Source route-key field; the pass number stays symbolic. -/
theorem tdm_key_head (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey j =
      String.singleton 'T' ++ ("DM" ++ toString (j.val + 1)) := by
  simpa only [Tile.Construction.Passes.Tdm.RouteFamily.routeKey, String.append_assoc] using
    congrArg (fun x : String => x ++ toString (j.val + 1))
      (show "TDM" = String.singleton 'T' ++ "DM" from rfl)

theorem ForeignHead.append {s : String} (h : ForeignHead s)
    (x : String) : ForeignHead (s ++ x) := by
  obtain ⟨c, tail, hD, hI, hs⟩ := h
  refine ⟨c, tail ++ x, hD, hI, ?_⟩
  simp only [hs, String.append_assoc]

/-- Case analysis of the semantic renderer, not the TRAVEL state table. -/
theorem trv_render_head (a : Tile.Construction.Travel.TrvControl.StateName) :
    ForeignHead (Tile.Construction.Travel.TrvControl.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "TRV.q" from
      ⟨'T', "RV.q", by decide, by decide, by decide⟩).append (toString n)
  | header mu =>
    cases mu with
    | D => exact ⟨'T', "RV.HD", by decide, by decide, by decide⟩
    | T => exact ⟨'T', "RV.HT", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "TRV.END." from
      ⟨'T', "RV.END.", by decide, by decide, by decide⟩).append
      (Tile.Construction.Travel.TrvControl.renderFinalKey key)

/-- Case analysis of the semantic renderer, not the LFT1 state table. -/
theorem lft1_render_head (a : Tile.Construction.Passes.Lift.Lft1Control.StateName) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Control.renderStateName a) := by
  cases a with
  | q n =>
    exact (show ForeignHead "LFT1.q" from
      ⟨'L', "FT1.q", by decide, by decide, by decide⟩).append (toString n)
  | header => exact ⟨'L', "FT1.H", by decide, by decide, by decide⟩
  | final key =>
    exact (show ForeignHead "LFT1.END." from
      ⟨'L', "FT1.END.", by decide, by decide, by decide⟩).append
      (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey key)

theorem trv_key_head (k : Tile.Construction.Travel.TrvKey.Key) :
    ForeignHead (Tile.Construction.Travel.TrvKey.keyName k) := by
  obtain ⟨tail, hk⟩ := Tile.Construction.Passes.Delay.DepositTravelQueries.key_prefix k
  simpa only [hk] using
    (show ForeignHead "TRV" from
      ⟨'T', "RV", by decide, by decide, by decide⟩).append tail

theorem lft1_key_head (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by
  cases k with
  | D => exact ⟨'L', "FT1D", by decide, by decide, by decide⟩
  | T => exact ⟨'L', "FT1T", by decide, by decide, by decide⟩

theorem dormant_field_head (s : String) :
    ForeignHead ("dormant-" ++ s) :=
  (show ForeignHead "dormant-" from
    ⟨'d', "ormant-", by decide, by decide, by decide⟩).append s

theorem dormant_bad_head : ForeignHead "dormant-bad" :=
  ⟨'d', "ormant-bad", by decide, by decide, by decide⟩

/-- Only the Option/FinalKey result is destructed, not the state. -/
theorem trv_reset_head (s : Tile.Construction.Travel.TrvControl.State) :
    ForeignHead (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  cases hf : Tile.Construction.Travel.TrvControl.finalKey s with
  | none =>
    simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using
      dormant_field_head (Tile.Construction.Travel.TrvControl.sourceStateName s)
  | some key =>
    cases key with
    | live k =>
      simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using trv_key_head k
    | dormantBad =>
      simpa only [Tile.Construction.Travel.TrvSpelling.resetTokenSpell, hf] using dormant_bad_head

theorem lft1_reset_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ForeignHead (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
  cases hf : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf] using
      dormant_field_head (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s)
  | some key =>
    cases key with
    | D =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] using lft1_key_head .D
    | T =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] using lft1_key_head .T
    | dormantBad =>
      simpa only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, hf] using
          dormant_bad_head

theorem q6_reset_head (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    ForeignHead (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k with
  | complete => exact ⟨'Q', "6SER-complete", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Tile.Construction.Prefix.State.sourceName s)

theorem probe_reset_head (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    ForeignHead (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k with
  | continueKey => exact ⟨'c', "ontinue", by decide, by decide, by decide⟩
  | terminalKey => exact ⟨'t', "erminal", by decide, by decide, by decide⟩
  | dormant s => exact dormant_field_head (Tile.Construction.Prefix.ProbeState.sourceName s)

theorem foreign_head (f : ForeignField) :
    ForeignHead (foreignSpell f) := by
  cases f with
  | trvState s => exact trv_render_head (Tile.Construction.Travel.TrvControl.stateName s)
  | lft1State s => exact lft1_render_head (Tile.Construction.Passes.Lift.Lft1Control.stateName s)
  | lftCopyState j =>
    exact (show ForeignHead "LFT." from
      ⟨'L', "FT.", by decide, by decide, by decide⟩).append
      (toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j))
  | tdmState j =>
    exact ⟨'T', "DM." ++ toString (j.val + 1),
      by decide, by decide, tdm_pass_head j⟩
  | tdnState j =>
    exact (show ForeignHead "TDN." from
      ⟨'T', "DN.", by decide, by decide, by decide⟩).append
      (toString (j.val + 1))
  | q6State s =>
    obtain ⟨tail, hs⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "Q6SER." from
        ⟨'Q', "6SER.", by decide, by decide, by decide⟩).append tail
  | probeState s =>
    obtain ⟨tail, hs⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    simpa only [foreignSpell, hs] using
      (show ForeignHead "P" from
        ⟨'P', "", by decide, by decide, by decide⟩).append tail
  | trvKey k => exact trv_key_head k
  | trvReset s => exact trv_reset_head s
  | lft1Key k => exact lft1_key_head k
  | lft1Reset s => exact lft1_reset_head s
  | lftCopyKey j =>
    exact (show ForeignHead "LFT" from
      ⟨'L', "FT", by decide, by decide, by decide⟩).append
      (toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j))
  | tdmKey j =>
    exact ⟨'T', "DM" ++ toString (j.val + 1),
      by decide, by decide, tdm_key_head j⟩
  | tdnKey j =>
    by_cases hj : j.val < 11
    · simpa only [foreignSpell, Tile.Construction.Passes.Tdn.Core.keyName, if_pos hj] using
        (show ForeignHead "TDN" from
          ⟨'T', "DN", by decide, by decide, by decide⟩).append (toString (j.val + 1))
    · simpa only [foreignSpell, Tile.Construction.Passes.Tdn.Core.keyName, if_neg hj] using
        (show ForeignHead "Q6SER-land" from
          ⟨'Q', "6SER-land", by decide, by decide, by decide⟩)
  | q6Reset k => exact q6_reset_head k
  | probeReset k => exact probe_reset_head k

/-- PRIMARY SHARED LEMMA: actual source field separation, with no
foreign-head, stock, codebook, or separation premise. Prefix lengths
specify where the fields begin; both tails remain arbitrary. -/
theorem structuralField_ne_foreign
    (field : InternalField) (foreign : ForeignField)
    (a b : String) (hlen : a.toList.length = b.toList.length)
    (u v : String) :
    a ++ fieldSpell field ++ u ≠ b ++ foreignSpell foreign ++ v := by
  obtain ⟨c, tail, hD, hI, hs⟩ := foreign_head foreign
  have h := structuralField_ne field a b hlen c hD hI u (tail ++ v)
  simpa only [hs, String.append_assoc] using h

theorem prefixed_state_ne_tdm (a b : String)
    (hlen : a.toList.length = b.toList.length) (s : DState)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (u v : String) :
    a ++ stateName s ++ u ≠ b ++ Tile.Construction.Passes.Tdm.Core.passName j ++ v := by
  exact structuralField_ne_foreign (.inl s) (.tdmState j) a b hlen u v

/-- Concrete native north spellings, with all state/pass/index fields
symbolic. This is about TDM's own LO, not nextLaunch's DELAY override. -/
theorem north_lo_ne_tdm_lo
    (mu : Mode) (p : Parity) (s : DState) (n : Nat)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (nu : Tile.Construction.Passes.Tdm.Core.Mode)
    (q : Tile.Construction.Passes.Tdm.Core.Parity) (m : Nat) :
    Tile.Construction.Passes.Delay.NorthSpelling.spell mu (.lo p s n) ≠
      Tile.Construction.Passes.Tdm.North.lo j nu q m := by
  let a := "c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++
    "," ++ paritySpell p ++ ":k"
  let b := "c43-r1-north[north17[base," ++ "lo[" ++
    Tile.Construction.Passes.Tdm.Core.parityName q ++ "," ++
    Tile.Construction.Passes.Tdm.Core.parityName q ++ ":k"
  have hlen : a.toList.length = b.toList.length := by
    simp only [a, b, String.toList_append, List.length_append,
      parity_length, tdm_parity_length]
  have h := prefixed_state_ne_tdm a b hlen s j
    ("," ++ toString n ++ "]" ++ "]]" ++ "~" ++ modeSpell mu)
    ("," ++ toString m ++ "]" ++ "]]" ++ (if nu then "~T" else "~D"))
  dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
    Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
    Tile.Construction.Passes.Tdm.North.stateName, Tile.Construction.Passes.Tdm.Core.modeSpell]
  simpa only [a, b, sourceStateName_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
    ← String.append_assoc, String.reduceAppend] using h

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

theorem tdm_lo_head
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (nu : Tile.Construction.Passes.Tdm.Core.Mode)
    (q : Tile.Construction.Passes.Tdm.Core.Parity) (m : Nat) :
    ∃ tail : String, Tile.Construction.Passes.Tdm.North.lo j nu q m = loHead ++ tail := by
  refine ⟨Tile.Construction.Passes.Tdm.Core.parityName q ++ "," ++
    Tile.Construction.Passes.Tdm.North.stateName j q ++ "," ++ toString m ++ "]" ++ "]]" ++
    (if nu then "~T" else "~D"), ?_⟩
  dsimp only [Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
    Tile.Construction.Passes.Tdm.Core.modeSpell, loHead]
  simp only [String.intercalate_cons_cons, String.intercalate_singleton,
    ← String.append_assoc, String.reduceAppend]

/-- All raw internal query constructors are covered, not only north queries. -/
theorem internal_ne_tdm_lo_proof {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (nu : Tile.Construction.Passes.Tdm.Core.Mode)
    (q : Tile.Construction.Passes.Tdm.Core.Parity) (m : Nat) :
    Tile.Construction.Passes.Delay.Spelling.spell g ≠ Tile.Construction.Passes.Tdm.North.lo j nu q
        m := by
  intro h
  obtain ⟨tail, ht⟩ := tdm_lo_head j nu q m
  obtain ⟨mu, p, s, n, rfl⟩ := internal_eq_loHead hq tail (h.trans ht)
  exact north_lo_ne_tdm_lo mu p s n j nu q m h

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
    (hq : InternalReceiverQuery e g)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (nu : Tile.Construction.Passes.Tdm.Core.Mode)
    (q : Tile.Construction.Passes.Tdm.Core.Parity) (m : Nat),
    Tile.Construction.Passes.Delay.Spelling.spell g ≠ Tile.Construction.Passes.Tdm.North.lo j nu q
        m :=
  @Tile.Construction.Passes.Delay.FieldGrammar.internal_ne_tdm_lo_proof
end
