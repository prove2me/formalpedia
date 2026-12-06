-- Prove2me | solution 1 for Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.tdn_inert
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:19:35.411004+00:00
-- url     : https://prove2.me/submissions/cf896fbc-c8cc-40c6-a6ab-0db372359cad

import Definitions.hex_7f.hex_2d.Def_Tile_Construction_Labels_WorldAtActCensus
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
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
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
import Init.Data.Vector.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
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
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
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
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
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
import Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp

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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Labels.WorldAtActCensusFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.WorldAtActCensusFrameZero

/-- `toString` of a string is the string (the simp lemma of the source environment). -/
theorem toString_string_eq (s : String) : toString s = s := rfl

/-- The launch character lists are the four framed constructor families.  The rule side is
normalised by rewriting: the four sides, the frame suffix `@F<-side>`, the side digit and the
parity letter are unfolded and each spelling is read back as characters
(`String.reduceToList`); the literal side is only unfolded.  Nothing is decided. -/
theorem launchChars_eq_flatMap :
    Tile.Construction.FrameZero.Z10BInert.launchChars =
      (List.finRange 4).flatMap (fun side : Fin 4 =>
        (Tile.Construction.Select.StoreSpelling.launchSet side).map String.toList) := by
  simp [toString_string_eq, Tile.Construction.FrameZero.Z10BInert.launchChars,
      Tile.Construction.Select.StoreSpelling.launchSet, List.finRange_succ,
    Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex, Fin.neg_def,
    Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    Tile.Construction.Family.SelectKeyedRoute.parityName, Nat.toString_eq_repr, Nat.repr_of_lt,
    Nat.digitChar, Nat.toDigits_of_lt_base]

/-- The launch labels are the literal character lists of the kernel check. -/
theorem launch_chars : ∀ i : Fin 4, ∀ L ∈ Tile.Construction.Select.StoreSpelling.launchSet i,
    L.toList ∈ Tile.Construction.FrameZero.Z10BInert.launchChars := by
  intro i L hL
  rw [launchChars_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hL⟩

theorem bfLit_eq : Tile.Construction.Select.StoreSpelling.bfChars =
    Tile.Construction.FrameZero.Z10BInert.bfLit := by
  simp only [Tile.Construction.Select.StoreSpelling.bfChars,
      Tile.Construction.FrameZero.Z10BInert.bfLit]

end Tile.Construction.Labels.WorldAtActCensusFrameZero



end

-- source: Tile.Construction.Family.FLaunchFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FLaunchFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLaunchStructuralProof

theorem CentreStem.lit {ℓ : String} (h : CentreSep ℓ) : CentreStem ℓ :=
  ⟨ℓ, "", h, by simp⟩

theorem CentreStem.append {ℓ : String} (h : CentreStem ℓ) (x : String) :
    CentreStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- The two literal heads are the rendering of the original source rule. -/
theorem lftLaunchHead_eq_rule (par : Bool) :
    lftLaunchHead par = lftLaunchRule par := by
  cases par <;> rfl

theorem fup_launch_prefix (side : Fin 4) (par : Bool) :
    fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup).toList := by
  let q := Tile.Construction.Family.SelectKeyedRoute.parityName (!par)
  let rest := toString side.val ++ ":north[north17[base,lo[" ++ q ++ "," ++ q ++
    ":kFUP.1,3]]]"
  refine ⟨rest.toList, ?_⟩
  rw [← String.toList_append]
  apply congrArg String.toList
  change ("c43-r1-" ++ "FUP") ++ rest = _
  simp [Tile.Construction.Labels.WorldAtActCensusFrameZero.toString_string_eq, fupLaunchPrefix, rest, q, Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    String.append_assoc]
  simp only [← String.append_assoc, String.reduceAppend]

theorem bterm_launch_eq (side : Fin 4) (par : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm = lftLaunchHead par := by
  rw [lftLaunchHead_eq_rule]
  rfl

/-- Every launch extends the FUP prefix or one parity-specific LFT head.
The proof eliminates source constructors and preserves an arbitrary frame suffix. -/
theorem launchChars_prefix_cover (L : List Char)
    (hL : L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars) :
    fupLaunchPrefix.toList <+: L ∨ ∃ par : Bool, (lftLaunchHead par).toList <+: L := by
  rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.launchChars_eq_flatMap] at hL
  obtain ⟨side, _, hside⟩ := List.mem_flatMap.mp hL
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hside
  unfold Tile.Construction.Select.StoreSpelling.launchSet at hs
  obtain ⟨par, _, hmem⟩ := List.mem_flatMap.mp hs
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hmem
  have hk : key = Tile.Construction.Family.SelectKeyedRoute.Key.fup ∨
      key = Tile.Construction.Family.SelectKeyedRoute.Key.bterm := by
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hkey
  rcases hk with rfl | rfl
  · left
    change fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup ++ _).toList
    rw [String.toList_append]
    exact (fup_launch_prefix side par).trans (List.prefix_append _ _)
  · right
    refine ⟨par, ?_⟩
    change (lftLaunchHead par).toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm ++ _).toList
    rw [bterm_launch_eq, String.toList_append]
    exact List.prefix_append _ _

/-- Incomparable prefixes cannot both extend to the same word. -/
theorem launch_prefix_excluded {p q L : List Char}
    (h : Tile.Construction.Prefix.Q6ECodebook.incomparable p q = true) (hq : q <+: L) : ¬ p <+:
        L := by
  intro hp
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.2

/-- Fixed source heads exclude every side and every appended frame label. -/
theorem CentreSep.of_clashes {p : String}
    (hbf : Tile.Construction.Prefix.Q6ECodebook.incomparable
        Tile.Construction.FrameZero.Z10BInert.bfLit p.toList = true)
    (hfup : Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList fupLaunchPrefix.toList =
        true)
    (hlft : ∀ par : Bool,
      Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList (lftLaunchRule par).toList =
          true) :
    CentreSep p := by
  refine ⟨hbf, ?_⟩
  intro L hL
  rcases launchChars_prefix_cover L hL with hp | ⟨par, hp⟩
  · exact launch_prefix_excluded hfup hp
  · rw [lftLaunchHead_eq_rule] at hp
    exact launch_prefix_excluded (hlft par) hp

theorem intercalate_head (s b : String) (l : List String) :
    ∃ r, String.intercalate s (b :: l) = b ++ r := by
  cases l with
  | nil => exact ⟨"", by simp [String.intercalate_singleton]⟩
  | cons c l =>
    exact ⟨s ++ String.intercalate s (c :: l), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : CentreStem a) (μ : Mode) :
    CentreStem (modeSpell μ a) :=
  h.append _

/-- A north17 label of a family other than `lo` separates by its family head. -/
theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact CentreStem.lit hf | apply CentreStem.append)

/-- The `lo` family: the head runs through the TDM state name `…:kTDM.`. -/
theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : family = "lo" ∨ CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) := by
  rcases hf with rfl | hf
  · obtain ⟨r, hr⟩ := intercalate_head "," (Tile.Construction.Passes.Tdm.North.stateName j p) fields
    unfold Tile.Construction.Passes.Tdm.North.localLab Tile.Construction.Passes.Tdm.North.baseLab
        Tile.Construction.Passes.Tdm.North.rawLab
    apply modeSpell_stem
    rw [String.intercalate_cons_cons, hr]
    unfold Tile.Construction.Passes.Tdm.North.stateName passName
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  · exact baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    CentreStem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
        localLab_stem _ _ _ _ _ (Or.inl rfl)

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdm.North.sa j μ p b) :=
        localLab_stem _ _ _ _ _ (Or.inr (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide)))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : CentreStem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    CentreStem (guidePortSpell j p g) := by
  cases g <;> (((repeat (first | unfold guidePortSpell | (fail "r5fl_unfold: nothing to unfold")))) <;> (try dsimp only)) <;> (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem shearSpelling_stem (c : String) (k : Nat) :
    CentreStem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · cases μ <;> cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : CentreStem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, CentreStem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n)) (hg : CentreStem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α)
    (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α)
    (f : α → List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
   
        | exact localLab_stem _ _ _ _ _ (by first
        | exact Or.inl rfl
        | exact Or.inr (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide)))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))
    · dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )
  · split <;> (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
   
        | exact transitionLab_stem _ _ _ _ _ _ (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
    )

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  (repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | (with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by exact Or.inl rfl)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> (first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
            String.intercalate_cons_cons,
            String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       (repeat (first
           | exact CentreStem.lit (by
               exact CentreSep.of_clashes (by decide) (by decide)
                 (by intro par; cases par <;> decide))
           | apply CentreStem.append))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals (first
        | (intro; (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))
        | (first
            | with_reducible exact resetStart_stem _ _ _
            | with_reducible exact nextLaunch_stem _ _ _
            | with_reducible exact shearSpelling_stem _ _
            | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                Tile.Construction.Passes.Tdm.RouteFamily.keyed, String.reduceAppend,
                    String.intercalate_cons_cons,
                    String.intercalate_singleton, ← String.append_assoc]
               apply modeSpell_stem
               (repeat (first
                   | exact CentreStem.lit (by
                       exact CentreSep.of_clashes (by decide) (by decide)
                         (by intro par; cases par <;> decide))
                   | apply CentreStem.append)))))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : CentreStem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : CentreStem g₁)
    (h₂ : CentreStem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) (h₃ : CentreStem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : CentreStem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo northBase Tile.Construction.Passes.Tdn.Core.stateName
      Tile.Construction.Passes.Tdn.Core.passName
  cases p <;> (simp only [← String.append_assoc]; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append)))

theorem q6serLaunch_stem (p : Parity) : CentreStem (q6serLaunch p) := by
  cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem nextLaunch_stem (j : Pass) (p : Parity) : CentreStem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

theorem shear_stem (crossed : String) (k : Nat) : CentreStem (shearSpelling crossed k) := by
  unfold shearSpelling; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem guideIn_stem (j : Pass) (p : Parity) : CentreStem (guideIn j p) := by
  unfold guideIn; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) :
    CentreStem (guideEdge j p k) := by
  unfold guideEdge; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem guideFork_stem (j : Pass) (p : Parity) : CentreStem (guideFork j p) := by
  unfold guideFork; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem resetStart_stem (j : Pass) (p : Parity) : CentreStem (resetStart j p) := by
  unfold resetStart; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem baseLab_stem (family : String) (fields : List String)
    (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab Tile.Construction.Passes.Tdn.Station.rawLab
      northBase
  simp only [← String.append_assoc]
  repeat (first | exact CentreStem.lit hf | apply CentreStem.append)

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (hf : family = "lo" ∨ CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  rcases hf with rfl | hf
  · obtain ⟨r, hr⟩ := intercalate_head "," (Tile.Construction.Passes.Tdn.Core.stateName j p) fields
    unfold Tile.Construction.Passes.Tdn.Station.localLab
        Tile.Construction.Passes.Tdn.Station.baseLab Tile.Construction.Passes.Tdn.Station.rawLab
      northBase
    rw [String.intercalate_cons_cons, hr]
    unfold Tile.Construction.Passes.Tdn.Core.stateName Tile.Construction.Passes.Tdn.Core.passName
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  · unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _ hf

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) (hf : CentreSep ("c43-r1-north[north17[base," ++ family ++ "[")) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _ hf

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _ (Or.inr (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide)))

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((CentreStem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.tailEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem tailFork_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.lowerEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem westIn_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.westEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem westArrive_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem upperStart_stem (j : Pass) (p : Parity) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    CentreStem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold Tile.Construction.Passes.Tdn.Route.headEdge | (first | unfold Tile.Construction.Passes.Tdn.Route.routeLabel | (first | unfold Tile.Construction.Passes.Tdn.Route.keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h
        | h
        | h
        | h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
     
          | exact localLab_stem _ _ _ _ (by first
          | exact Or.inl rfl
          | exact Or.inr (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide)))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
    · rcases hfinish with h
        | h
        | h
        | h
        | h
        | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
     
          | exact transitionLab_stem _ _ _ _ _ (by
              exact CentreSep.of_clashes (by decide) (by decide)
                (by intro par; cases par <;> decide))
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))
  · split
    · exact transitionLab_stem _ _ _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  · subst hm; (try dsimp only); (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS
    (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;>
    split <;>
    simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;>
    (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;>
        (((repeat (first | unfold Tile.Construction.Passes.Tdn.GuideFork.guideRelabel | (fail "r5fl_unfold: nothing to unfold")))) <;>
        (try dsimp only)) <;>
        (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> (repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by exact Or.inl rfl)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> ((try simp only [baseTile,
                  clearAndSet]) <;> ((repeat (first | unfold shearLabel | (fail "r5fl_unfold: nothing to unfold")))) <;> (try
                                                          dsimp only) <;> (try simp only [baseTile,
                  clearAndSet])) <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> (repeat (with_reducible
            first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems.** Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route)
begins with a separating literal stem.  Proof: each generator index produces a
stock tile, and every stock tile satisfies `TdnStem.TS` by the structural walk
above. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => CentreStem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

theorem render_stem {g : FGlue} (h : CentreStem g.1) :
    CentreStem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- A label with a separating head is inert. -/
theorem CentreStem.inert {ℓ : String} (h : CentreStem ℓ) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  have hp : p.toList <+: (p ++ rest).toList := ⟨rest.toList, String.toList_append.symm⟩
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h1
  refine ⟨fun hb => ?_, fun i hl => ?_⟩
  · rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.bfLit_eq] at hb
    rcases List.prefix_or_prefix_of_prefix hb hp with h' | h'
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.1
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.2
  · have hc := Tile.Construction.Labels.WorldAtActCensusFrameZero.launch_chars i _ hl
    exact h2 _ hc hp

/-- **TDN (legs, stations, routes) is inert** (every frame). -/
theorem tdn_inert_proof (j : Fin 4) (k : Tile.Construction.Family.F0Tdn.componentFamily.Index)
    (d : Direction 3)
    (s : String) (hs : Tile.Construction.Family.F0Tdn.componentFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTdn.tdn_stem k _ s hs)).inert

end FLaunchStructuralProof

end Tile.Construction.Family.FLaunchFree



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FLaunchFree in
open Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.Construction.Family.F0TaggedCore in
theorem solution :
    ∀ (j : Fin 4) (k : Tile.Construction.Family.F0Tdn.componentFamily.Index)
    (d : Direction 3)
    (s : String) (hs : Tile.Construction.Family.F0Tdn.componentFamily.gen k d = some s),
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  @Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.tdn_inert_proof
end
