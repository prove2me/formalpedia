-- Prove2me | solution 1 for Tile.Construction.Travel.TrvLabelDir.recvDir_functional
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:30:24.093888+00:00
-- url     : https://prove2.me/submissions/98d4b264-3319-4396-8571-9e1fca7e7556

import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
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

/-- Every TRAVEL launch starts `c43-r1-north`. -/
theorem trv_launch_prefix (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ rest : List Char, (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList =
      'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'n' :: rest := by
  cases k <;>
  (dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch, Tile.Construction.Travel.TrvRoute.trvLaunch, Tile.Construction.Travel.TrvRoute.delayLaunch, Tile.Construction.Travel.TrvRoute.tdmLaunch, Tile.Construction.Travel.TrvRoute.tdnLaunch, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Passes.Delay.NorthSpelling.spell, Tile.Construction.Passes.Delay.NorthSpelling.portSpell, Tile.Construction.Passes.Delay.NorthSpelling.northBase, Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab, Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.Core.modeSpell] at ⊢) <;> simp []

/-- The ten heads are pairwise incomparable (45 literal prefix checks). -/
theorem tagsP_pairwise : tagsP.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeP_lt (a : Port) : codeP a < tagsP.length := by
  cases a <;> (dsimp only [codeP, tagsP]; decide)

/-- **Every port spelling starts with the head of its constructor.** -/
theorem portSpell_tag (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) (a : Port) :
    ∃ r, (portSpell p k a).toList = tagsP[codeP a]'(codeP_lt a) ++ r := by
  rcases a with i | _ | (_ | _) | ⟨_ | _, i⟩ | _ | i | _ | _ | i | _
  case launch =>
    obtain ⟨rest, hr⟩ := trv_launch_prefix p k
    exact ⟨rest, by dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP]; rw [hr]; rfl⟩
  all_goals
    (dsimp only [portSpell, Function.comp, portRL, spellRL, tagsP, codeP,
      Tile.Construction.Travel.TrvRoute.tailEdge, Tile.Construction.Travel.TrvRoute.tailFork,
      Tile.Construction.Travel.TrvRoute.lowerStart, Tile.Construction.Travel.TrvRoute.lowerEdge,
      Tile.Construction.Travel.TrvRoute.westIn, Tile.Construction.Travel.TrvRoute.westEdge,
      Tile.Construction.Travel.TrvRoute.westArrive, Tile.Construction.Travel.TrvRoute.upperStart,
      Tile.Construction.Travel.TrvRoute.headEdge, Tile.Construction.Travel.TrvRoute.routeLabel,
      Tile.Construction.Travel.TrvRoute.keyed, intercalate1, intercalate2, intercalate3, intercalate4]
     simp)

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

theorem stationTags_pairwise :
    stationTags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide +kernel

/-- The bridge direction words separate. -/
theorem outIn_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- The bridge direction words separate (whole word). -/
theorem outIn_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_avoid (n : StateName) : ∀ ch ∈ (renderStateName n).toList, ¬ Delim ch := by
  intro ch hch hd
  have hall : ∀ s : String, (s.toList.all fun c => c != ',' && c != ']') = true →
      ch ∈ s.toList → False := by
    intro s hs hm
    have := List.all_eq_true.mp hs ch hm
    rcases hd with rfl | rfl <;> simp at this
  rcases n with i | m | k
  · simp only [renderStateName, String.toList_append, List.mem_append] at hch
    rcases hch with h | h
    · exact hall "TRV.q" (by decide) h
    · have hdig := digits_isDigit i ch (by simpa using h)
      rcases hd with rfl | rfl <;> simp at hdig
  · cases m
    · exact hall _ (by decide) hch
    · exact hall _ (by decide) hch
  · rcases k with k | _
    · cases k <;> exact hall _ (by decide) hch
    · exact hall _ (by decide) hch

theorem trv_renderStateName_inj {n n' : StateName}
    (h : (renderStateName n).toList = (renderStateName n').toList) : n = n' := by
  rcases n with i | m | k <;> rcases n' with j | m' | k' <;>
  (try cases m) <;> (try cases m') <;>
  (try rcases k with k | _) <;> (try rcases k' with k' | _) <;>
  (try cases k) <;> (try cases k') <;>
  simp [renderStateName, renderFinalKey, Tile.Construction.Travel.TrvKey.keyName] at h ⊢ <;> omega

theorem trv_name_split (hN : TrvNameCodebook) (x x' : State) (c c' : Char) (r r' : List Char)
    (hc : c = ',' ∨ c = ']') (hc' : c' = ',' ∨ c' = ']') :
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList ++ c :: r =
      (Tile.Construction.Travel.TrvControl.sourceStateName x').toList ++ c' :: r' ↔
        x = x' ∧ c = c' ∧ r = r' := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rw [split_avoid Delim (trv_name_avoid _) (trv_name_avoid _) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨hN (trv_renderStateName_inj h), h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

theorem trv_resetToken_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (x x' : State) :
    (Tile.Construction.Travel.TrvSpelling.resetTokenSpell x).toList =
      (Tile.Construction.Travel.TrvSpelling.resetTokenSpell x').toList ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := trv_name_head x
    obtain ⟨r', hr'⟩ := trv_name_head x'
    unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell at h
    cases hk : finalKey x with
    | none =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            simp only [String.toList_append, List.append_cancel_left_eq] at h
            exact hN (trv_renderStateName_inj h)
        | some k' =>
            rw [hk, hk'] at h
            rcases k' with k' | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k'
              simp [hr, hq] at h
            · simp [hr] at h
    | some k =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            rcases k with k | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k
              simp [hr', hq] at h
            · simp [hr'] at h
        | some k' =>
            rw [hk, hk'] at h
            have hkk : k = k' := by
              rcases k with k | _ <;> rcases k' with k' | _ <;>
              (try cases k) <;> (try cases k') <;>
              simp [Tile.Construction.Travel.TrvKey.keyName] at h ⊢
            exact hF x x' (by rw [hk, hk', hkk]) (by rw [hk]; rfl)
  · rintro rfl; rfl

@[simp] theorem trv_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList =
      (Tile.Construction.Travel.TrvSpelling.bitSpell b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell]

@[simp] theorem trv_parity_split (p p' : Tile.Construction.Travel.J.Parity) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell]

@[simp] theorem trv_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.bitSpell b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell]

theorem codeTG_lt {a : GLab} (ha : CanonT a = true) : codeTG a < stationTags.length := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | (dsimp only [codeTG, stationTags]; decide)

/-- Every canonical TRAVEL station spelling starts with the head of its constructor. -/
theorem trv_spellG_head (a : GLab) (ha : CanonT a = true) :
    ∃ r, (spellG a).toList = stationTags[codeTG a]'(codeTG_lt ha) ++ r := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT, codeTG,
        stationTags, baseT.guidePortT, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Travel.TrvSpelling.guidePortSpell,
        Tile.Construction.Travel.TrvSpelling.resetStartSpell]) <;> simp <;> exact ⟨_, rfl⟩)

theorem codeTG_eq {a a' : GLab} (ha : CanonT a = true) (ha' : CanonT a' = true)
    (h : (spellG a).toList = (spellG a').toList) : codeTG a = codeTG a' := by
  obtain ⟨r, hr⟩ := trv_spellG_head a ha
  obtain ⟨r', hr'⟩ := trv_spellG_head a' ha'
  exact sep_of_pairwise stationTags_pairwise (codeTG_lt ha) (codeTG_lt ha') (hr ▸ hr' ▸ h)

/-- **The one inversion**: a canonical TRAVEL label is rebuilt from its code and its fields. -/
theorem decompTG (a : GLab) (ha : CanonT a = true) :
    a = buildTG (codeTG a) (fieldsTG a) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | rfl

/-- The TRAVEL store edge names separate. -/
theorem trv_storeEdgeSpell_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e)).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Construction.Travel.TrvSpelling.storeEdgeSpell] <;> simp

/-- The TRAVEL store edge names separate (whole word). -/
theorem trv_storeEdgeSpell_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e)).toList =
      (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Construction.Travel.TrvSpelling.storeEdgeSpell] <;> simp

/-- **The TRAVEL station spelling is injective on the canonical labels** (from the two table
codebooks).  Equal spellings have equal heads, so `a'` is rebuilt from the code of `a`
(`decompTG`); then one case split on `a` compares the fields. -/
theorem trv_spellG_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (a a' : GLab)
    (ha : CanonT a = true) (ha' : CanonT a' = true) (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  clear h
  have hc := codeTG_eq ha ha' h'
  have hd := decompTG a' ha'
  rw [← hc] at hd
  clear hc
  generalize fieldsTG a' = F at hd
  subst hd
  obtain ⟨p', x', b', n', e', bit', se', gi'⟩ := F
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [codeTG, buildTG, CanonT, privBase, isCur] at h' ha' ⊢) <;>
     (simp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT] at h') <;>
     ((dsimp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Travel.TrvSpelling.guidePortSpell, Tile.Construction.Travel.TrvSpelling.resetStartSpell, Tile.Construction.Travel.TrvSpelling.transitionTuple, Tile.Construction.Travel.TrvSpelling.sourceStateName] at h' ⊢) <;> simp (disch := decide) [baseT.guidePortT, trv_name_split hN, trv_resetToken_inj hN hF, trv_storeEdgeSpell_toList_append_inj, outIn_toList_append_inj, trv_storeEdgeSpell_toList_inj, outIn_toList_inj] at h' ⊢ <;>
       (try simp_all [Fin.ext_iff]) <;> (try omega) <;> tauto))

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

theorem keyIdx_injective : Function.Injective keyIdx := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [keyIdx] at h)

theorem keyIdx_lt (k : Key) : keyIdx k < 11 := by cases k <;> decide

theorem trvCode_injective : Function.Injective trvCode := by
  intro a b h
  rcases a with n | (_ | _) | (k | _) <;> rcases b with n' | (_ | _) | (k' | _) <;>
    simp only [trvCode] at h <;>
    first
    | rfl
    | (have := keyIdx_lt k; omega)
    | (have := keyIdx_lt k'; omega)
    | (have := keyIdx_lt k; have := keyIdx_lt k'; rw [keyIdx_injective h])
    | (congr 1; omega)
    | omega

/-- The one kernel run of the TRAVEL name checker. -/
theorem trvMask_true : trvMask = true := by decide +kernel

/-- **`TrvNameCodebook`**: the 649 TRAVEL state names are distinct. -/
theorem trvName : Tile.Construction.Passes.Delay.SpellFaithful2.TrvNameCodebook :=
  injective_of_nodup stateName trvCode trvCode_injective (maskCheck_nodup trvMask_true)

/-- The one kernel run of the TRAVEL final-key checker. -/
theorem trvFinal_true : trvFinalCheck = true := by decide +kernel

theorem trv_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp trvFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`TrvFinalCodebook`**: a TRAVEL final key is carried by one state only. -/
theorem trvFinal : Tile.Construction.Passes.Delay.SpellFaithful2.TrvFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply trvName
  rw [trv_final_name x k hk, trv_final_name x' k (h ▸ hk)]

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

end Lift

end Tile.Construction.Family.FStationCodebook



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem northPort_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;>
    (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guidePort_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem rst_c7 (p : Parity) (k : Key) : Char7 'r' (Tile.Construction.Travel.TrvRoute.resetStart p
    k) := by
  dsimp only [Char7, Tile.Construction.Travel.TrvRoute.resetStart]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

theorem launch_c7 (p : Parity) (k : Key) : Char7 'n'
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) :=
  Tile.Construction.Passes.Delay.SpellFaithful2.trv_launch_prefix p k

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem keyName_notBr (k : Key) : NotBr (keyName k) ∧ (keyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : Key) (base : String) : NotBr
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem port_notBr (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    NotBr (portSpell p k π) := by
  obtain ⟨base, hb⟩ := port_keyed p k π hπ
  rw [hb]
  exact keyed_notBr k base

theorem modeD_notBr : NotBr "D" ∧ ("D" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem modeT_notBr : NotBr "T" ∧ ("T" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem tildeD_notBr : NotBr "~D" ∧ ("~D" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem tildeT_notBr : NotBr "~T" ∧ ("~T" : String).toList ≠ [] :=
    ⟨by unfold NotBr; decide, by decide⟩

theorem delayLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.delayLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeD_notBr.1
    · exact modeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.delayLaunch
      Tile.Construction.Passes.Delay.NorthSpelling.spell
    apply notBr_append
    · exact modeT_notBr.1
    · exact modeT_notBr.2

theorem tdmLaunch_notBr (p : Parity) (μ : Tile.Construction.Travel.TrvKey.Mode) :
    NotBr (Tile.Construction.Travel.TrvRoute.tdmLaunch p μ) := by
  cases μ
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeD_notBr.1
    · exact tildeD_notBr.2
  · unfold Tile.Construction.Travel.TrvRoute.tdmLaunch Tile.Construction.Passes.Tdm.North.lo
      Tile.Construction.Passes.Tdm.North.localLab
      Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.Core.modeSpell
    apply notBr_append
    · exact tildeT_notBr.1
    · exact tildeT_notBr.2

theorem stateName_trv (n : StateName) : ∃ r, renderStateName n = "TRV." ++ r := by
  rcases n with i | (_ | _) | k
  · exact ⟨"q" ++ toString i, by simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩
  · exact ⟨"HD", rfl⟩
  · exact ⟨"HT", rfl⟩
  · exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩

/-- Two literal prefixes of the same length of one label are equal. -/
theorem pre_ne {L : String} (cs ds : List Char) (hl : cs.length = ds.length) (hne : cs ≠ ds)
    (h1 : ∃ r, L.toList = cs ++ r) (h2 : ∃ r, L.toList = ds ++ r) : False := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  rw [hr] at hr'
  exact hne (List.append_inj hr' hl).1

theorem tdn_pre28 (p : Parity) (n : Nat) :
    ∃ r, (Tile.Construction.Travel.TrvRoute.tdnLaunch p n).toList =
        "c43-r1-north[north17[base,lo".toList ++ r := by
  dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]; simp []

theorem tdn_pre (p : Parity) (n : Nat) :
    ∃ (c : Char) (r : List Char), (Tile.Construction.Travel.TrvRoute.tdnLaunch p n).toList =
      "c43-r1-north[north17[base,lo[".toList ++ c :: ',' :: c :: ':' :: 'k' :: 'T' :: 'D' :: r := by
  cases p
  · refine ⟨'e', ?_⟩
    dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch, paritySpell]; simp []
  · refine ⟨'o', ?_⟩
    dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch, paritySpell]; simp []

theorem lo_pre (p : Parity) (s : State) (m : Nat) :
    ∃ (c : Char) (r : List Char), (northPortSpell (.lo p s m)).toList =
      "c43-r1-north[north17[base,lo[".toList ++ c :: ',' :: c :: ':' :: 'k' :: 'T' :: 'R' :: r := by
  obtain ⟨r, hr⟩ := stateName_trv (stateName s)
  cases p
  · refine ⟨'e', ?_⟩
    dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
      Tile.Construction.Travel.TrvControl.sourceStateName, paritySpell]
    rw [hr]; simp []
  · refine ⟨'o', ?_⟩
    dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
      Tile.Construction.Travel.TrvControl.sourceStateName, paritySpell]
    rw [hr]; simp []

theorem north_ne_tdn (g : NorthPort) (p : Parity) (n : Nat) :
    northPortSpell g ≠ Tile.Construction.Travel.TrvRoute.tdnLaunch p n := by
  intro h
  cases g with
  | lo q s m =>
    obtain ⟨c, r, hr⟩ := lo_pre q s m
    obtain ⟨c', r', hr'⟩ := tdn_pre p n
    rw [← h, hr] at hr'
    have := (List.append_inj hr' rfl).2
    simp only [List.cons.injEq] at this
    exact absurd this.2.2.2.2.2.2.1 (by decide)
  | ln q s e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,ln".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | bi q s =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,bi".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | cp q s =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,cp".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | branch q s b =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,br".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | q q s b =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,q[".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | d q s b =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,d[".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | sa q s b =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,sa".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | store tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,st".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | northPath tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,np".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | evenJog tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,ev".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | evenDrop tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,ev".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | oddRepair tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,od".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | returnPath tr e =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[base,re".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | bridge tr k o =>
    exact pre_ne (L := Tile.Construction.Travel.TrvRoute.tdnLaunch p n)
        ("c43-r1-north[north17[bridge,".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

theorem codeP_eq' {p p' : Parity} {k k' : Key} {a b : Port}
    (h : (portSpell p k a).toList = (portSpell p' k' b).toList) :
    Tile.Construction.Passes.Delay.SpellFaithful2.codeP a =
        Tile.Construction.Passes.Delay.SpellFaithful2.codeP b := by
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_tag p k a
  obtain ⟨r', hr'⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.portSpell_tag p' k' b
  exact Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
      Tile.Construction.Passes.Delay.SpellFaithful2.tagsP_pairwise
    (Tile.Construction.Passes.Delay.SpellFaithful2.codeP_lt a)
        (Tile.Construction.Passes.Delay.SpellFaithful2.codeP_lt b) (hr ▸ hr' ▸ h)

/-- **Equal port spellings have equal receiving directions** (any parities and keys). -/
theorem port_dir {p p' : Parity} {k k' : Key} {a b : Port}
    (h : portSpell p k a = portSpell p' k' b) : inDir a = inDir b := by
  have h' := congrArg String.toList h
  have hc := codeP_eq' h'
  rcases a with i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ <;>
  rcases b with i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ <;>
  first
    | rfl
    | (dsimp only [Tile.Construction.Passes.Delay.SpellFaithful2.codeP] at hc; omega)
    | ((try cases f) <;> (try cases f') <;>
       (dsimp only [portSpell, Function.comp, portRL, spellRL,
         Tile.Construction.Travel.TrvRoute.tailEdge, Tile.Construction.Travel.TrvRoute.lowerEdge,
             Tile.Construction.Travel.TrvRoute.headEdge,
         Tile.Construction.Travel.TrvRoute.routeLabel, Tile.Construction.Travel.TrvRoute.keyed,
         Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
             Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] at h') <;>
       simp (disch := decide) at h' <;>
       first
       | rfl
       | (obtain ⟨-, hi, -⟩ := h'; rw [show i = i' from Fin.ext hi])
       | (obtain ⟨-, hi⟩ := h'; rw [show i = i' from Fin.ext hi])
       | (rw [show i = i' from Fin.ext h'.2.1])
       | (rw [show i = i' from Fin.ext h'.1]))

/-- A TRAVEL launch read as a station label is the header LU label, received on `zm`. -/
theorem trv_launch_dir (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) (p : Parity)
    (μ : Tile.Construction.Travel.TrvKey.Mode)
    (h : spellG γ = Tile.Construction.Travel.TrvRoute.trvLaunch p.flip μ) : dirG γ =
        inDir .launch := by
  have hγ0 : spellG γ = spellG (.rdr p.flip (Tile.Construction.Travel.TrvControl.initial μ)
      (.lo false 3)) := h
  rw [Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
      Tile.Construction.Family.FStationCodebook.trvName
    Tile.Construction.Family.FStationCodebook.trvFinal _ _ hγ rfl hγ0]
  rfl

/-- A station label against a port label. -/
theorem station_port (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true)
    (p : Parity) (k : Key)
    (π : Port) (h : spellG γ = portSpell p k π) : dirG γ = inDir π := by
  by_cases hπ : π = .launch
  · subst hπ
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨-, p', x, hg⟩
    · -- a north label against a launch
      have hs := station_endsBr γ hγ
      cases k with
      | contD => exact trv_launch_dir γ hγ p .D h
      | contT => exact trv_launch_dir γ hγ p .T h
      | nextD => exact trv_launch_dir γ hγ p .D h
      | nextT => exact trv_launch_dir γ hγ p .T h
      | delayD => rw [h] at hs; exact (not_endsBr_notBr hs (delayLaunch_notBr p.flip .D)).elim
      | delayT => rw [h] at hs; exact (not_endsBr_notBr hs (delayLaunch_notBr p.flip .T)).elim
      | tdmD => rw [h] at hs; exact (not_endsBr_notBr hs (tdmLaunch_notBr p.flip .D)).elim
      | tdmT => rw [h] at hs; exact (not_endsBr_notBr hs (tdmLaunch_notBr p.flip .T)).elim
      | tdn0 => exact (north_ne_tdn g p.flip 1 (hg.symm.trans h)).elim
      | tdn1 => exact (north_ne_tdn g p.flip 4 (hg.symm.trans h)).elim
      | tdn3 => exact (north_ne_tdn g p.flip 10 (hg.symm.trans h)).elim
    · exfalso
      have H := launch_c7 p k
      rw [← show portSpell p k .launch = Tile.Construction.Travel.TrvRoute.nextLaunch p k from
          rfl, ← h, hg] at H
      rcases guidePort_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · exfalso
      have H := launch_c7 p k
      rw [← show portSpell p k .launch = Tile.Construction.Travel.TrvRoute.nextLaunch p k from
          rfl, ← h, hg] at H
      exact absurd (char7_eq (reset_c7 p' x) H) (by decide)
  · exfalso
    exact not_endsBr_notBr (station_endsBr γ hγ) (h ▸ port_notBr p k π hπ)

/-- A station label against a reset start. -/
theorem station_rst (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ = true)
    (p : Parity) (k : Key)
    (h : spellG γ = Tile.Construction.Travel.TrvRoute.resetStart p k) : dirG γ = ym := by
  have H := rst_c7 p k
  rw [← h] at H
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨hd, -⟩
  · rw [hg] at H; exact absurd (char7_eq (northPort_c7 g) H) (by decide)
  · rw [hg] at H
    rcases guidePort_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
  · exact hd

/-- A port label against a reset start. -/
theorem port_rst (p : Parity) (k : Key) (π : Port) (p' : Parity) (k' : Key)
    (h : portSpell p k π = Tile.Construction.Travel.TrvRoute.resetStart p' k') : False := by
  by_cases hπ : π = .launch
  · subst hπ
    have H := launch_c7 p k
    rw [← show portSpell p k .launch = Tile.Construction.Travel.TrvRoute.nextLaunch p k from rfl, h]
        at H
    exact absurd (char7_eq (rst_c7 p' k') H) (by decide)
  · exact not_endsBr_notBr (h ▸ rst_endsBr p' k') (port_notBr p k π hπ)

/-- **The receiving direction of a TRAVEL label is a function of its spelling.** -/
theorem recvDir_functional_proof {L : String} {d d' : Direction 3} (h : RecvDir L d)
    (h' : RecvDir L d') : d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;>
  rcases h' with ⟨γ', hγ', he, rfl⟩ | ⟨p', k', π', he, rfl⟩ | ⟨p', k', he, rfl⟩
  · rw [Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
      Tile.Construction.Family.FStationCodebook.trvName
      Tile.Construction.Family.FStationCodebook.trvFinal _ _ hγ hγ' he.symm]
  · exact station_port γ hγ p' k' π' he.symm
  · exact station_rst γ hγ p' k' he.symm
  · exact (station_port γ' hγ' p k π he).symm
  · exact port_dir he.symm
  · exact (port_rst p k π p' k' he.symm).elim
  · exact (station_rst γ' hγ' p k he).symm
  · exact (port_rst p' k' π' p k he).elim
  · rfl

end Tile.Construction.Travel.TrvLabelDir



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvLabelDir in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName) in
open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell) in
open Tile.Construction.Travel.TrvKey (Key keyName) in
open Tile.Construction.Family.SelectKeyedRoute (Port) in
open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL) in
open Tile.Construction.Passes.Lift.Lift1J (LL dirF) in
open Tile.Construction.Passes.Out.BtermLiftJ (inDir) in
open Tile.Construction.Travel.TrvStationOrient (EndsBr) in
theorem solution :
    ∀ {L : String} {d d' : Direction 3} (h : RecvDir L d)
    (h' : RecvDir L d'),
    d = d' :=
  @Tile.Construction.Travel.TrvLabelDir.recvDir_functional_proof
end
