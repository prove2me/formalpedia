-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.FieldGrammar.trv_internal_receiver_source
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:19:37.765801+00:00
-- url     : https://prove2.me/submissions/9ac0b450-2279-4f0b-8a84-2dc35eed859f

import Definitions.hex_21.hex_5b.Def_Tile_Construction_Passes_Delay_TrvStationExclusion
import Theorems.hex_98.hex_6c.Thm_Tile_Construction_Passes_Delay_FieldGrammar_internal_ne_tdm_lo
import Definitions.hex_93.hex_db.Def_Tile_Construction_Travel_TrvFamily
import Theorems.hex_ae.hex_de.Thm_Tile_Construction_Passes_Delay_FieldGrammar_internal_eq_dly_lo3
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Data.String.ToNat
import Mathlib.Tactic.DeriveFintype
import Init.Core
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.PropLemmas
import Init.Util
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Vector.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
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
import Init.Ext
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
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Directed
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
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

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

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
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

end Tile.Construction.Travel.TrvStation



end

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

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem trv_fibre_eq_union (e : Direction 3) (p : GluePort String) :
    trvFamily.fibre e p =
      Tile.Construction.Travel.TrvStation.stationFamily.fibre e p ∪
        Tile.Construction.Travel.TrvRoute.routeFamily.fibre e p := by
  simp only [trvFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Passes.Delay.FrameExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FrameExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.WestSpelling

theorem guidePortSpell_mode_suffix
    (μ : Mode) (p : Parity) (s : DState) (g : GuidePort) :
    ∃ stem : String,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p s g =
        stem ++ modeSpell μ := by
  cases g with
  | entrance =>
      refine ⟨"c43-r1-guide-in[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl
  | edge i =>
      refine ⟨"c43-r1-edge[guide," ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "," ++
        toString i.val ++ "]~", ?_⟩
      rfl
  | fork =>
      refine ⟨"c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.StateView.stateName s ++ "]~", ?_⟩
      rfl

theorem query_spell_mode_suffix
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    ∃ (stem : String) (μ : Mode), spell g = stem ++ modeSpell μ := by
  cases hq with
  | north μ port =>
      refine ⟨Tile.Construction.Passes.Delay.NorthSpelling.portSpell port ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.spell,
        String.append_assoc]
  | guide μ p s port =>
      obtain ⟨stem, hs⟩ := guidePortSpell_mode_suffix μ p s port
      exact ⟨stem, μ, hs⟩
  | resetStart μ p token =>
      refine ⟨"c43-r1-reset-start[" ++ paritySpell p ++ "," ++
        Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token ++
        "]~", μ, ?_⟩
      rfl
  | west g =>
      rcases g with ⟨μ, p, k, port⟩
      refine ⟨Tile.Construction.Passes.Delay.WestSpelling.portSpell p port ++
        "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,
        String.append_assoc]
  | route μ p k port =>
      refine ⟨routePortSpell p port ++ "#" ++
        Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~",
        μ, ?_⟩
      simp [Tile.Construction.Passes.Delay.Spelling.spell, routeSpell, String.append_assoc]

end Tile.Construction.Passes.Delay.FrameExclusion



end

-- source: Tile.Construction.Passes.Delay.OriginBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.OriginBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

/-- An unframed closed boundary port cannot have the DELAY mode suffix. -/
theorem query_ne_closed_port {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (s : String) : spell g ≠ s ++ "]" := by
  obtain ⟨stem,μ,hs⟩ := query_spell_mode_suffix hq
  rw [hs]
  intro h
  have hp := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    stem (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) s "]" (by cases μ <;> decide) h
  cases μ <;> simp [Tile.Construction.Passes.Delay.WestSpelling.modeSpell] at hp

end Tile.Construction.Passes.Delay.OriginBoundary



end

-- source: Tile.Construction.Passes.Delay.TrvStationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvStationExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩

theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]

@[simp] theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]

@[simp] theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]

@[simp] theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]

@[simp] theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _

theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

theorem station_no_internal_member {e : Direction 3} {g : Tile.Construction.Passes.Delay.Core.Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String)
    (ht : t ∈ stationFamily.fibre e (some (Tile.Construction.Passes.Delay.Spelling.spell g))) :
        False := by
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨p,s,b,q,hm⟩ := mem_stationFamily_stock_iff t |>.mp hs
  obtain ⟨a,ha⟩ := station_face_closed p s b q t hm e _ hf
  exact query_ne_closed_port hq a ha

/-- Internal DELAY receiver origins in the actual TRV component must come
from its routes; their terminal launch alternatives remain explicit work. -/
theorem trv_internal_receiver_iff {e : Direction 3} {g : Tile.Construction.Passes.Delay.Core.Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.fibre e
        (some (Tile.Construction.Passes.Delay.Spelling.spell g)) ↔
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.fibre e
          (some (Tile.Construction.Passes.Delay.Spelling.spell g)) := by
  rw [Tile.Construction.Travel.TrvFamily.trv_fibre_eq_union,Finset.mem_union]
  exact or_iff_right (station_no_internal_member hq t)

end Tile.Construction.Passes.Delay.TrvStationExclusion



end

-- source: Tile.Construction.Passes.Delay.TrvRouteExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TrvRouteExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary

open Tile.Construction.Passes.Delay.OriginBoundary

/-- The mode separator is part of every internal DELAY query. -/
theorem query_mode_tail {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    (spell g).toList.reverse.take 2 = ['D','~'] ∨
      (spell g).toList.reverse.take 2 = ['T','~'] := by
  cases hq with
  | north μ a =>
    cases μ <;> (dsimp only [spell,Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | guide μ p s a =>
    cases a <;> cases μ <;> (dsimp only
                                [spell,Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | resetStart μ p k =>
    cases μ <;> (dsimp only [spell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | west w =>
    rcases w with ⟨μ,p,k,a⟩
    cases μ <;> simp [spell,Tile.Construction.Passes.Delay.WestSpelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.toList_append,
          List.reverse_append]
  | route μ p k a =>
    cases μ <;> simp [spell,routeSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.toList_append,
          List.reverse_append]

/-- Semantic route keys, rather than route offsets or state rows, distinguish
all private TRV wires from the DELAY mode suffix. -/
theorem query_ne_keyed {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    spell g ≠ Tile.Construction.Travel.TrvRoute.keyed k base := by
  intro h
  have ht := query_mode_tail hq
  rw [h] at ht
  cases k <;> simp [Tile.Construction.Travel.TrvRoute.keyed,Tile.Construction.Travel.TrvKey.keyName,
    String.toList_append,List.reverse_append] at ht

/-- A serial source role can expose a foreign query only through its explicit
terminal override. The hypothesis concerns its private input/edge alphabet,
not source ownership, reachability, or the desired receiver conclusion. -/
theorem serial_final_of_face (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (e : Direction 3) (s : String)
    (hin : s ≠ incoming) (hedge : ∀ n, s ≠ edge n)
    (hf : Tile.Construction.Travel.TrvRoute.serialTile xs producer incoming edge finalPort i e =
        some s) :
    i.val + 1 = xs.length ∧ finalPort = some (e,s) := by
  by_cases hi : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Travel.TrvRoute.point xs i) (Tile.Construction.Travel.TrvRoute.prior xs
          producer i)
  · have h : (if i.val = 0 then incoming else edge (i.val - 1)) = s := by
      exact Option.some.inj (by simpa only [Tile.Construction.Travel.TrvRoute.serialTile,hi,
                                  ite_true] using hf)
    by_cases hz : i.val = 0
    · exact False.elim (hin (by simpa only [hz,ite_true] using h.symm))
    · exact False.elim (hedge _ (by simpa only [hz,ite_false] using h.symm))
  · by_cases hn : i.val + 1 < xs.length
    · simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_pos hn] at hf
      by_cases ho : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Travel.TrvRoute.point xs i)
          (Tile.Construction.Travel.TrvRoute.point xs ⟨i.val + 1, hn⟩)
      · have h : edge i.val = s := by
          simp only at hf
          rw [if_pos ho] at hf
          exact Option.some.inj hf
        exact False.elim (hedge _ h.symm)
      · simp only at hf
        rw [if_neg ho] at hf
        cases hf
    · have hlast : i.val + 1 = xs.length := by omega
      simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_neg hn] at hf
      cases finalPort with
      | none =>
        simp only at hf
        cases hf
      | some port =>
        rcases port with ⟨d,l⟩
        by_cases hd : e = d
        · have hl : l = s := by
            simp only at hf
            rw [if_pos hd] at hf
            exact Option.some.inj hf
          subst d
          subst l
          exact ⟨hlast, rfl⟩
        · simp only at hf
          rw [if_neg hd] at hf
          cases hf

open Tile.Construction.Travel.TrvRoute

@[simp] theorem classified_append (p k xs ys) :
    ClassifiedPiece p k (xs ++ ys) ↔
      ClassifiedPiece p k xs ∧ ClassifiedPiece p k ys := by
  simp [ClassifiedPiece, or_imp, forall_and]

theorem serial_classified (p k xs producer incoming edge finalPort)
    (hin : ∀ e g, InternalReceiverQuery e g → spell g ≠ incoming)
    (hedge : ∀ e g, InternalReceiverQuery e g → ∀ n, spell g ≠ edge n)
    (hfinal : ∀ e g, InternalReceiverQuery e g →
      finalPort = some (e, spell g) → e = zp ∧ spell g = nextLaunch p k) :
    ClassifiedPiece p k (serialPiece xs producer incoming edge finalPort) := by
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  intro e g hq hf
  exact hfinal e g hq (serial_final_of_face xs producer incoming edge finalPort i e
    (spell g) (hin e g hq) (hedge e g hq) hf).2

theorem tail_classified (p k x) : ClassifiedPiece p k (tailPiece p k x) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_closed_port hq _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g hq hf
    have h := (Prod.mk.inj (Option.some.inj hf)).2
    exact False.elim (query_ne_keyed hq k _ h.symm)

theorem lower_classified (p k first x) :
    ClassifiedPiece p k (lowerPiece p k first x) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_keyed hq k _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g hq hf
    have h := (Prod.mk.inj (Option.some.inj hf)).2
    exact False.elim (query_ne_keyed hq k _ h.symm)

theorem forks_classified (p k) :
    ClassifiedTile p k (tailForkTile p k) ∧
      ClassifiedTile p k (middleForkTile p k) := by
  constructor <;> intro e g hq hf
  · simp only [tailForkTile] at hf
    split_ifs at hf <;> first
      | cases hf
      | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)
  · simp only [middleForkTile] at hf
    split_ifs at hf <;> first
      | cases hf
      | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)

theorem west_classified (p k x) : ClassifiedPiece p k (westPiece p k x) := by
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  intro e g hq hf
  simp only [westTile] at hf
  split_ifs at hf <;> first
    | cases hf
    | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)

theorem head_classified (p k) : ClassifiedPiece p k (headPiece p k) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_keyed hq k _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g _ hf
    have h := Prod.mk.inj (Option.some.inj hf)
    exact ⟨h.1.symm, h.2.symm⟩

/-- Every DELAY query matched by an actual keyed TRV route is its upward
terminal receiver launch. Private wires and forks are excluded directly from
source spelling; no stock equality or reachability premise is carried.
`nextLaunch` retains all eleven source keys, including both DELAY handoffs and
TRV/TDM/TDN continuations. This is a necessary-case classifier, not a claim that
all terminal launches are DELAY queries. -/
theorem routePiece_query_handoff (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5)
    (m : Position 3 × PhysicalTile 3 String) (hm : m ∈ routePiece p k n)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (hf : m.2 e = some (spell g)) : e = zp ∧ spell g = nextLaunch p k := by
  have hall : ClassifiedPiece p k (routePiece p k n) := by
    unfold routePiece
    simp only [classified_append]
    refine ⟨⟨⟨tail_classified p k _, ?_⟩, ?_⟩, head_classified p k⟩
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst m
      exact (forks_classified p k).1
    · intro m hm
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hm
      have hs : ∀ (last : Bool) (j : ℕ), ClassifiedPiece p k (segmentPiece p k last j) := by
        intro last j
        unfold segmentPiece
        simp only [classified_append]
        refine ⟨⟨lower_classified p k _ _, west_classified p k _⟩, ?_⟩
        intro m hm
        simp only [List.mem_singleton] at hm
        subst m
        exact (forks_classified p k).2
      exact hs _ _ m hm
  exact hall m hm e g hq hf

/-- The actual family-indexed route tile satisfies the same terminal classifier. -/
theorem routeTile_query_handoff (i : RouteIndex)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (hf : routeTile i e = some (spell g)) :
    e = zp ∧ spell g = nextLaunch i.1.1 i.1.2.1 := by
  exact routePiece_query_handoff i.1.1 i.1.2.1 i.1.2.2 _
    (List.getElem_mem i.2.isLt) hq hf

end Tile.Construction.Passes.Delay.TrvRouteExclusion



end

-- source: Tile.Construction.Passes.Delay.Census0
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Census0

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Passes.Delay.Spelling (spell)

open Tile.Construction.Passes.Delay.FrameExclusion (InternalReceiverQuery)

theorem northBase_closed (raw : String) :
    Tile.Construction.Travel.TrvSpelling.northBase raw =
      ("c43-r1-north[north17[base," ++ raw ++ "]") ++ "]" := by
  unfold Tile.Construction.Travel.TrvSpelling.northBase
  rw [show ("]]" : String) = "]" ++ "]" by decide]
  simp only [String.append_assoc]

end Tile.Construction.Passes.Delay.Census0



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

theorem trv_tdmLaunch_ne {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g)
    (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode) :
    Tile.Construction.Passes.Delay.Spelling.spell g ≠ Tile.Construction.Travel.TrvRoute.tdmLaunch p
        mu := by
  exact internal_ne_tdm_lo hq ⟨0, by decide⟩
    (Tile.Construction.Travel.TrvRoute.tdmMode mu) (Tile.Construction.Travel.TrvRoute.boolParity p)
        3

/-- All eleven source launch branches remain. Only the two real DELAY branches
can match; their LO index is reflected without SpellFacts.north_pre. -/
theorem trv_launch_lo3_source {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (q : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g =
        Tile.Construction.Travel.TrvRoute.nextLaunch q k) :
    Tile.Construction.Passes.Delay.Census0.IsLo3 g := by
  have hcl : ∀ s : String, Tile.Construction.Passes.Delay.Spelling.spell g ≠ s ++ "]" :=
    fun s => Tile.Construction.Passes.Delay.OriginBoundary.query_ne_closed_port hq s
  have htrv : ∀ q' mu,
      Tile.Construction.Passes.Delay.Spelling.spell g ≠ Tile.Construction.Travel.TrvRoute.trvLaunch
          q' mu := by
    intro q' mu h'
    exact hcl _ (h'.trans (by
      dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
          Tile.Construction.Travel.TrvSpelling.northPortSpell]
      exact Tile.Construction.Passes.Delay.Census0.northBase_closed _))
  have htdn : ∀ q' n,
      Tile.Construction.Passes.Delay.Spelling.spell g ≠ Tile.Construction.Travel.TrvRoute.tdnLaunch
          q' n := by
    intro q' n h'
    exact hcl _ (h'.trans (by
      dsimp only [Tile.Construction.Travel.TrvRoute.tdnLaunch]
      rw [show (",3]]]" : String) = ",3]]" ++ "]" from rfl,
        ← String.append_assoc]))
  have hdly : ∀ q' mu,
      Tile.Construction.Passes.Delay.Spelling.spell g =
          Tile.Construction.Travel.TrvRoute.delayLaunch q' mu →
        Tile.Construction.Passes.Delay.Census0.IsLo3 g := by
    intro q' mu h'
    exact internal_eq_dly_lo3 hq (Tile.Construction.Travel.TrvRoute.delayMode mu) q'
      Tile.Construction.Passes.Delay.Control.initial h'
  cases k
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact absurd h (htrv _ _)
  · exact hdly _ _ h
  · exact hdly _ _ h
  · exact absurd h (trv_tdmLaunch_ne hq _ _)
  · exact absurd h (trv_tdmLaunch_ne hq _ _)
  · exact absurd h (htdn _ _)
  · exact absurd h (htdn _ _)
  · exact absurd h (htdn _ _)

/-- Actual family instantiation: reuse the existing station exclusion and
route handoff theorem. This adds the missing source label classification. -/
theorem trv_internal_receiver_source_proof {e : Direction 3} {g : Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.fibre e
      (some (Tile.Construction.Passes.Delay.Spelling.spell g))) :
    e = zp ∧ Tile.Construction.Passes.Delay.Census0.IsLo3 g := by
  rw [Tile.Construction.Passes.Delay.TrvStationExclusion.trv_internal_receiver_iff hq] at ht
  obtain ⟨hrs, hrf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hrs
  obtain ⟨hz, hl⟩ :=
    Tile.Construction.Passes.Delay.TrvRouteExclusion.routeTile_query_handoff i hq hrf
  exact ⟨hz, trv_launch_lo3_source hq _ _ hl⟩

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
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.fibre e
      (some (Tile.Construction.Passes.Delay.Spelling.spell g))),
    e = zp ∧ Tile.Construction.Passes.Delay.Census0.IsLo3 g :=
  @Tile.Construction.Passes.Delay.FieldGrammar.trv_internal_receiver_source_proof
end
