-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.LabelDir.base_ne_shear
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:05:55.139833+00:00
-- url     : https://prove2.me/submissions/63d68798-a424-4455-aa3c-eb16248aa4d5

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

-- source: Tile.Construction.Passes.Lift.SpellFaithful (macro-body dependencies)
section

namespace Tile.Construction.Passes.Lift.SpellFaithful

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful

end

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

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

/-- **A tagged list never agrees with a list headed by a tag incomparable with every tag.** -/
theorem ne_of_all_incomp {tags : List (List Char)} {X : List Char}
    (hX : ∀ t ∈ tags, ¬ t <+: X ∧ ¬ X <+: t) {i : ℕ} (hi : i < tags.length) {r r' : List Char} :
    tags[i] ++ r ≠ X ++ r' := by
  intro h
  have h1 : tags[i] <+: X ++ r' := h ▸ List.prefix_append _ _
  have h2 : X <+: X ++ r' := List.prefix_append _ _
  have hm := hX tags[i] (List.getElem_mem hi)
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · exact hm.1 h3
  · exact hm.2 h3

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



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

theorem phi_ln (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.ln e)).toList.map phi =
      (spellN (castP jm) p b (.ln e)).toList ++ (modeStr μ).toList := by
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

theorem phi_bi (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.bi)).toList.map phi =
      (spellN (castP jm) p b (.bi)).toList ++ (modeStr μ).toList := by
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

theorem phi_cp (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.cp)).toList.map phi =
      (spellN (castP jm) p b (.cp)).toList ++ (modeStr μ).toList := by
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

theorem phi_branch (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.branch v)).toList.map phi =
      (spellN (castP jm) p b (.branch v)).toList ++ (modeStr μ).toList := by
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

theorem phi_q (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.q v)).toList.map phi =
      (spellN (castP jm) p b (.q v)).toList ++ (modeStr μ).toList := by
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

theorem phi_d (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.d v)).toList.map phi =
      (spellN (castP jm) p b (.d v)).toList ++ (modeStr μ).toList := by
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

theorem phi_sa (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.sa v)).toList.map phi =
      (spellN (castP jm) p b (.sa v)).toList ++ (modeStr μ).toList := by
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

theorem phi_store' (jm : Pass) (μ : Mode) (p b : Bool)
    (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (spellM jm μ p b (.store e)).toList.map phi =
      (spellN (castP jm) p b (.store e)).toList ++ (modeStr μ).toList := by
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

theorem phi_northPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.northPath k)).toList.map phi =
      (spellN (castP jm) p b (.northPath k)).toList ++ (modeStr μ).toList := by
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

theorem phi_evenJog (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenJog e)).toList.map phi =
      (spellN (castP jm) p b (.evenJog e)).toList ++ (modeStr μ).toList := by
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

theorem phi_evenDrop (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenDrop e)).toList.map phi =
      (spellN (castP jm) p b (.evenDrop e)).toList ++ (modeStr μ).toList := by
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

theorem phi_oddRepair (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.oddRepair k)).toList.map phi =
      (spellN (castP jm) p b (.oddRepair k)).toList ++ (modeStr μ).toList := by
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

theorem phi_returnPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.returnPath k)).toList.map phi =
      (spellN (castP jm) p b (.returnPath k)).toList ++ (modeStr μ).toList := by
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

theorem phi_bridge (jm : Pass) (μ : Mode) (p b : Bool) (k : Fin 2) (o : Bool) :
    (spellM jm μ p b (.bridge k o)).toList.map phi =
      (spellN (castP jm) p b (.bridge k o)).toList ++ (modeStr μ).toList := by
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

theorem phi_guideIn (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .entrance)).toList.map phi =
      (spellN (castP jm) p b (.guide .entrance)).toList ++ (modeStr μ).toList := by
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

theorem phi_guideEdge (jm : Pass) (μ : Mode) (p b : Bool) (i : Fin 62) :
    (spellM jm μ p b (.guide (.edge i))).toList.map phi =
      (spellN (castP jm) p b (.guide (.edge i))).toList ++ (modeStr μ).toList := by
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

theorem phi_guideFork (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .fork)).toList.map phi =
      (spellN (castP jm) p b (.guide .fork)).toList ++ (modeStr μ).toList := by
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

theorem phi_reset (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.reset)).toList.map phi =
      (spellN (castP jm) p b (.reset)).toList ++ (modeStr μ).toList := by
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

theorem phi_spellM (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : NS l) :
    (spellM jm μ p b l).toList.map phi =
      (spellN (castP jm) p b l).toList ++ (modeStr μ).toList := by
  cases l with
  | shear l k => exact hl.elim
  | missing => exact hl.elim
  | lo nxt n => exact phi_lo jm μ p b nxt n
  | ln e => exact phi_ln jm μ p b e
  | bi => exact phi_bi jm μ p b
  | cp => exact phi_cp jm μ p b
  | branch v => exact phi_branch jm μ p b v
  | q v => exact phi_q jm μ p b v
  | d v => exact phi_d jm μ p b v
  | sa v => exact phi_sa jm μ p b v
  | store e => exact phi_store' jm μ p b e
  | northPath k => exact phi_northPath jm μ p b k
  | evenJog e => exact phi_evenJog jm μ p b e
  | evenDrop e => exact phi_evenDrop jm μ p b e
  | oddRepair k => exact phi_oddRepair jm μ p b k
  | returnPath k => exact phi_returnPath jm μ p b k
  | bridge k o => exact phi_bridge jm μ p b k o
  | guide g =>
    cases g with
    | entrance => exact phi_guideIn jm μ p b
    | edge i => exact phi_guideEdge jm μ p b i
    | fork => exact phi_guideFork jm μ p b
  | reset => exact phi_reset jm μ p b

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

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS phi_spellM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN spellG_head codeG_lt ne_of_all_incomp)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem ns_of_canon (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    ∃ j p b l, NS l ∧ (γ = .rdr j p l ∨ γ = .prv j p b l) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · refine ⟨j, p, false, l, ?_, Or.inl rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl)
  · refine ⟨j, p, b, l, ?_, Or.inr rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl) |
      exact absurd hs (Bool.eq_false_iff.mp rfl)

theorem phi_spellGM (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    (spellGM jm μ γ).toList.map phi =
      (spellG (setP (castP jm) γ)).toList ++ (modeStr μ).toList := by
  obtain ⟨j, p, b, l, hl, rfl | rfl⟩ := ns_of_canon γ hγ hs
  · exact phi_spellM jm μ p false l hl
  · exact phi_spellM jm μ p b l hl

theorem shearM_toList (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) (k : ℕ) :
    (spellGM jm μ (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdm,".toList ++ ((spellGM jm μ (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellGM, spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
  simp

theorem tdm_head_incomp : ∀ t ∈ tagsN, ¬ t <+: "c43-r1-shear[tdm,".toList ∧
    ¬ "c43-r1-shear[tdm,".toList <+: t := by decide

theorem phi_shear_head : ("c43-r1-shear[tdm,".toList).map phi = "c43-r1-shear[tdm,".toList := by
  decide

/-- A non-shear label against a shear label. -/
theorem base_ne_shear_proof {jm jm' : Pass} {μ μ' : Mode} {γ : GLab} (hγ : CanonN γ = true)
    (hs : NSN γ = true) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) (k : ℕ)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' (.prv j p b (.shear l k))).toList) : False := by
  have h1 := congrArg (List.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, shearM_toList, List.map_append, phi_shear_head] at h1
  obtain ⟨r, hr⟩ := spellG_head (setP (castP jm) γ)
  rw [hr, List.append_assoc] at h1
  exact ne_of_all_incomp tdm_head_incomp (codeG_lt _) h1

end Tile.Construction.Passes.Tdm.LabelDir



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.LabelDir in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core (Pass Mode) in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab) in
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN) in
open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM) in
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional) in
theorem solution :
    ∀ {jm jm' : Pass} {μ μ' : Mode} {γ : GLab} (hγ : CanonN γ = true)
    (hs : NSN γ = true) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) (k : ℕ)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' (.prv j p b (.shear l k))).toList),
    False :=
  @Tile.Construction.Passes.Tdm.LabelDir.base_ne_shear_proof
end
