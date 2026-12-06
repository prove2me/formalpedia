-- Prove2me | solution 1 for Tile.Construction.Probe.Terminal.star_seam_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T19:04:41.90141+00:00
-- url     : https://prove2.me/submissions/0ce4a654-c425-4506-ade5-d2c64c37f4c7

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_11.hex_4f.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_classShaped_base
import Theorems.hex_74.hex_2e.Thm_Tile_Construction_Family_ProbeTailOwnForeign_foreign_absent
import Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem
import Theorems.hex_25.hex_60.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_q6e_fibre_mem
import Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
import Theorems.hex_f5.hex_01.Thm_Tile_Construction_Family_FSide_f_side_ok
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.GetElem
import Mathlib
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Monad
import Std.Data.String.ToNat
import Init.Control.Id
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Util
import Mathlib.Computability.Primrec.List
import Init.Data.Array.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Filter
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Lean
import Lean.Elab.Tactic
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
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
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Ext
import Init.Tactics
import Init.WFExtrinsicFix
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
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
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
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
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
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Prefix.ProbeStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeGuide

open Tile.Construction.Prefix.ProbeStationShift

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm, zp, yp]

end Tile.Construction.Prefix.ProbeStation



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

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

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.ProbeSemantics
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeSemantics

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.Probe

@[simp] theorem stationTile_finalFork (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile ⟨(p, s, b), finalForkIndex p s b⟩ =
      forkTile p s b := by
  simp [Tile.Construction.Prefix.ProbeFamily.stationTile, finalForkIndex, stationPiece,
    stationPrefix, List.getElem_append_right]

/-- The source reset key records terminal completion exactly. -/
@[simp] theorem resetKey_eq_terminalKey_iff (s : State) :
    resetKey s = .terminalKey ↔ s = .done true := by
  cases s <;> simp [resetKey]
  case done b => cases b <;> simp [resetKey]

/-- The final decision fork's race-facing port carries the source reset key. -/
theorem fork_reset_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b yp = some (.resetStart p (resetKey (step s b).2)) := by
  simp [forkTile, xm, zp, yp]

/-- Reading a literal prefix never evaluates the symbolic suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- A fixed character mismatch refutes `startsWith` without reducing either
suffix. -/
theorem startsWith_false_of_char_mismatch
    (text pat : String) (k : Nat) (a b : Char)
    (hpat : pat.toList[k]? = some a)
    (htext : text.toList[k]? = some b)
    (hne : a ≠ b) :
    text.startsWith pat = false := by
  cases h : text.startsWith pat with
  | false => rfl
  | true =>
      have hp : pat.toList <+: text.toList :=
        String.startsWith_string_iff.mp h
      obtain ⟨tail, htail⟩ := hp
      have hk : k < pat.toList.length :=
        (List.getElem?_eq_some_iff.mp hpat).1
      have hget : text.toList[k]? = pat.toList[k]? := by
        rw [← htail, List.getElem?_append_left hk]
      have hab : some b = some a :=
        htext.symm.trans (hget.trans hpat)
      exact (hne (Option.some.inj hab).symm).elim

/-- A literal head is a prefix of itself followed by an opaque suffix. -/
theorem startsWith_append_self (pre tail : String) :
    (pre ++ tail).startsWith pre = true := by
  apply String.startsWith_string_iff.mpr
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change
    (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? =
      some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem northBridge_char7
    (tr : Tile.Construction.Prefix.ProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    (northPortSpell (.bridge tr number outgoing)).toList[7]? = some 'n' := by
  change
    ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
      toString number.val ++ "," ++ (if outgoing then "out" else "in") ++
      "]]").toList[7]? = some 'n'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-north[north17[bridge," _ (by decide)]
  decide

theorem northPortSpell_char7 :
    ∀ n : NorthPort, (northPortSpell n).toList[7]? = some 'n'
  | .lo p s level => northBase_char7 _
  | .ln p s edge => northBase_char7 _
  | .bi p s => northBase_char7 _
  | .cp p s => northBase_char7 _
  | .branch p s b => northBase_char7 _
  | .q p s b => northBase_char7 _
  | .d p s b => northBase_char7 _
  | .sa p s b => northBase_char7 _
  | .store tr edge => northBase_char7 _
  | .northPath tr edge => northBase_char7 _
  | .evenJog tr edge => northBase_char7 _
  | .evenDrop tr edge => northBase_char7 _
  | .oddRepair tr edge => northBase_char7 _
  | .returnPath tr edge => northBase_char7 _
  | .bridge tr number outgoing => northBridge_char7 tr number outgoing

theorem guideEntrance_char13 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[13]? = some 'i' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[13]? = some 'i'
  simp only [String.append_assoc]
  rw [prefix_char 13 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEntrance_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-in[" _ (by decide)]
  decide

theorem guideEdge_char7
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).toList[7]? = some 'e' := by
  change
    ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
      toString i.val ++ "]").toList[7]? = some 'e'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-edge[guide," _ (by decide)]
  decide

theorem guideFork_char7 (p : Parity) (s : State) :
    (guidePortSpell p s .fork).toList[7]? = some 'g' := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").toList[7]? = some 'g'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-guide-fork[" _ (by decide)]
  decide

theorem northPortSpell_not_fork (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-guide-fork[" 7 'g' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem northPortSpell_not_reset (n : NorthPort) :
    (northPortSpell n).startsWith "c43-r1-reset-start[" = false :=
  startsWith_false_of_char_mismatch
    (northPortSpell n) "c43-r1-reset-start[" 7 'r' 'n'
    (by decide) (northPortSpell_char7 n) (by decide)

theorem guideEntrance_not_fork (p : Parity) (s : State) :
    (guidePortSpell p s .entrance).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s .entrance) "c43-r1-guide-fork[" 13 'f' 'i'
    (by decide) (guideEntrance_char13 p s) (by decide)

theorem guideEdge_not_fork
    (p : Parity) (s : State) (i : Fin 62) :
    (guidePortSpell p s (.edge i)).startsWith
      "c43-r1-guide-fork[" = false :=
  startsWith_false_of_char_mismatch
    (guidePortSpell p s (.edge i)) "c43-r1-guide-fork[" 7 'g' 'e'
    (by decide) (guideEdge_char7 p s i) (by decide)

theorem guideFork_startsWith (p : Parity) (s : State) :
    (guidePortSpell p s .fork).startsWith
      "c43-r1-guide-fork[" = true := by
  change
    ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]").startsWith
        "c43-r1-guide-fork[" = true
  simp only [String.append_assoc]
  exact startsWith_append_self _ _

theorem guidePortSpell_not_reset
    (p : Parity) (s : State) (g : GuidePort) :
    (guidePortSpell p s g).startsWith "c43-r1-reset-start[" = false := by
  cases g with
  | entrance =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .entrance) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideEntrance_char7 p s) (by decide)
  | edge i =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s (.edge i)) "c43-r1-reset-start[" 7 'r' 'e'
        (by decide) (guideEdge_char7 p s i) (by decide)
  | fork =>
      exact startsWith_false_of_char_mismatch
        (guidePortSpell p s .fork) "c43-r1-reset-start[" 7 'r' 'g'
        (by decide) (guideFork_char7 p s) (by decide)

theorem resetStart_char7 (p : Parity) (k : ResetKey) :
    (labelSpell (.resetStart p k)).toList[7]? = some 'r' := by
  change
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell k ++ "]").toList[7]? =
      some 'r'
  simp only [String.append_assoc]
  rw [prefix_char 7 "c43-r1-reset-start[" _ (by decide)]
  decide

theorem resetStart_not_fork (p : Parity) (k : ResetKey) :
    forkPrefix (some (.resetStart p k)) = false := by
  change (labelSpell (.resetStart p k)).startsWith "c43-r1-guide-fork[" = false
  exact startsWith_false_of_char_mismatch
    (labelSpell (.resetStart p k)) "c43-r1-guide-fork[" 7 'g' 'r'
    (by decide) (resetStart_char7 p k) (by decide)

theorem forkPrefix_iff (o : Option Label) :
    forkPrefix o = true ↔ ∃ p s, o = some (.guide p s .fork) := by
  cases o with
  | none => simp [forkPrefix]
  | some l =>
    cases l with
    | north n =>
      have hfalse : forkPrefix (some (.north n)) = false := by
        change
          (northPortSpell n).startsWith "c43-r1-guide-fork[" = false
        exact northPortSpell_not_fork n
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, s, h⟩
        have h' : (.north n : Label) = .guide p s .fork :=
          Option.some.inj h
        cases h'
    | guide p s g =>
      cases g with
      | entrance =>
          have hfalse :
              forkPrefix (some (.guide p s .entrance)) = false := by
            change
              (guidePortSpell p s .entrance).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEntrance_not_fork p s
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s .entrance : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | edge i =>
          have hfalse :
              forkPrefix (some (.guide p s (.edge i))) = false := by
            change
              (guidePortSpell p s (.edge i)).startsWith
                "c43-r1-guide-fork[" = false
            exact guideEdge_not_fork p s i
          rw [hfalse]
          constructor
          · intro h
            cases h
          · rintro ⟨p', s', h⟩
            have h' : (.guide p s (.edge i) : Label) =
                .guide p' s' .fork := Option.some.inj h
            injection h' with hp hs hg
            cases hg
      | fork =>
          constructor
          · intro _
            exact ⟨p, s, rfl⟩
          · intro _
            change
              (guidePortSpell p s .fork).startsWith
                "c43-r1-guide-fork[" = true
            exact guideFork_startsWith p s
    | resetStart p k =>
      rw [resetStart_not_fork p k]
      constructor
      · intro h
        cases h
      · rintro ⟨p', s', h⟩
        have h' : (.resetStart p k : Label) = .guide p' s' .fork :=
          Option.some.inj h
        cases h'

theorem bitsCode_no_l (w : List Bool) :
    'l' ∉ (Tile.Construction.Prefix.State.bitsCode w).toList := by
  induction w with
  | nil => simp [Tile.Construction.Prefix.State.bitsCode]
  | cons b w ih => cases b <;> simp [Tile.Construction.Prefix.State.bitsCode, String.toList_append,
      ih]

theorem sourceName_no_l (s : State) : 'l' ∉ (sourceName s).toList := by
  have append_no_l (a b : String) (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
      'l' ∉ (a ++ b).toList := by
    intro h
    have h' : 'l' ∈ a.toList ++ b.toList := by
      simpa only [String.toList_append] using h
    rcases List.mem_append.mp h' with h' | h'
    · exact ha h'
    · exact hb h'
  cases s with
  | head => decide
  | bad => decide
  | start p =>
      exact append_no_l "PROBE6.S.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits0 p =>
      exact append_no_l "PROBE6.P.b1.seen0.p" (Tile.Construction.Prefix.State.bitsCode p.1)
        (by decide) (bitsCode_no_l p.1)
  | digits1 borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | ending borrow p =>
      cases borrow <;>
        exact append_no_l _ (Tile.Construction.Prefix.State.bitsCode p.1)
          (by decide) (bitsCode_no_l p.1)
  | done borrow => cases borrow <;> decide

theorem string_endsWith_iff (s q : String) :
    s.endsWith q = true ↔ q.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp

theorem endsWith_append_self (pre tail : String) :
    (pre ++ tail).endsWith tail = true := by
  apply (string_endsWith_iff _ _).mpr
  rw [String.toList_append]
  exact List.suffix_append _ _

theorem endsWith_false_of_no_l (text : String)
    (hn : 'l' ∉ text.toList) :
    text.endsWith ",terminal]" = false := by
  cases h : text.endsWith ",terminal]" with
  | false => rfl
  | true =>
      have hs := (string_endsWith_iff text ",terminal]").mp h
      have hm : 'l' ∈ ",terminal]".toList := by decide
      exact (hn (hs.subset hm)).elim

theorem resetStart_continue_no_l (p : Parity) :
    'l' ∉ (labelSpell (.resetStart p .continueKey)).toList := by
  change 'l' ∉
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "continue" ++ "]").toList
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨⟨⟨(by decide), ?_⟩, (by decide)⟩, (by decide)⟩, (by decide)⟩
  cases p <;> decide

theorem resetStart_terminal_true (p : Parity) :
    terminalPort (some (.resetStart p .terminalKey)) = true := by
  have hpre :
      (labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").startsWith
        "c43-r1-reset-start[" = true
    simp only [String.append_assoc]
    exact startsWith_append_self _ _
  have hsuff :
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]" = true := by
    change
      ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ "terminal" ++ "]").endsWith
        ",terminal]" = true
    have hlit : "," ++ ("terminal" ++ "]") = ",terminal]" := by decide
    calc
      _ = (("c43-r1-reset-start[" ++ paritySpell p) ++ ",terminal]").endsWith
          ",terminal]" := by
        simp only [String.append_assoc, hlit]
      _ = true := endsWith_append_self _ _
  change
    ((labelSpell (.resetStart p .terminalKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .terminalKey)).endsWith ",terminal]") = true
  rw [hpre, hsuff]
  rfl

theorem resetStart_continue_false (p : Parity) :
    terminalPort (some (.resetStart p .continueKey)) = false := by
  change
    ((labelSpell (.resetStart p .continueKey)).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p .continueKey)).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_continue_no_l p)]
  exact Bool.and_false _

theorem append_no_l (a b : String)
    (ha : 'l' ∉ a.toList) (hb : 'l' ∉ b.toList) :
    'l' ∉ (a ++ b).toList := by
  intro h
  have h' : 'l' ∈ a.toList ++ b.toList := by
    simpa only [String.toList_append] using h
  rcases List.mem_append.mp h' with h' | h'
  · exact ha h'
  · exact hb h'

theorem resetStart_dormant_no_l (p : Parity) (s : State) :
    'l' ∉ (labelSpell (.resetStart p (.dormant s))).toList := by
  have hp : 'l' ∉ (paritySpell p).toList := by
    cases p <;> decide
  have hhead : 'l' ∉ ("c43-r1-reset-start[" ++ paritySpell p).toList :=
    append_no_l _ _ (by decide) hp
  have hcomma : 'l' ∉
      (("c43-r1-reset-start[" ++ paritySpell p) ++ ",").toList :=
    append_no_l _ _ hhead (by decide)
  have hkey : 'l' ∉ ("dormant-" ++ sourceName s).toList :=
    append_no_l _ _ (by decide) (sourceName_no_l s)
  change 'l' ∉
    (((("c43-r1-reset-start[" ++ paritySpell p) ++ ",") ++
      ("dormant-" ++ sourceName s)) ++ "]").toList
  exact append_no_l _ _ (append_no_l _ _ hcomma hkey) (by decide)

theorem resetStart_dormant_false (p : Parity) (s : State) :
    terminalPort (some (.resetStart p (.dormant s))) = false := by
  change
    ((labelSpell (.resetStart p (.dormant s))).startsWith
        "c43-r1-reset-start[" &&
      (labelSpell (.resetStart p (.dormant s))).endsWith ",terminal]") = false
  rw [endsWith_false_of_no_l _ (resetStart_dormant_no_l p s)]
  exact Bool.and_false _

theorem terminalPort_iff (o : Option Label) :
    terminalPort o = true ↔ ∃ p, o = some (.resetStart p .terminalKey) := by
  cases o with
  | none => simp [terminalPort]
  | some l =>
    cases l with
    | north n =>
      have hfalse : terminalPort (some (.north n)) = false := by
        change
          ((northPortSpell n).startsWith "c43-r1-reset-start[" &&
            (northPortSpell n).endsWith ",terminal]") = false
        rw [northPortSpell_not_reset n]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p, h⟩
        have h' : (.north n : Label) =
            .resetStart p .terminalKey := Option.some.inj h
        cases h'
    | guide p s g =>
      have hfalse : terminalPort (some (.guide p s g)) = false := by
        change
          ((guidePortSpell p s g).startsWith "c43-r1-reset-start[" &&
            (guidePortSpell p s g).endsWith ",terminal]") = false
        rw [guidePortSpell_not_reset p s g]
        rfl
      rw [hfalse]
      constructor
      · intro h
        cases h
      · rintro ⟨p', h⟩
        have h' : (.guide p s g : Label) =
            .resetStart p' .terminalKey := Option.some.inj h
        cases h'
    | resetStart p k =>
      cases k with
      | terminalKey =>
        rw [resetStart_terminal_true p]
        constructor
        · intro _
          exact ⟨p, rfl⟩
        · intro _
          rfl
      | continueKey =>
        rw [resetStart_continue_false p]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p .continueKey : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'
      | dormant s =>
        rw [resetStart_dormant_false p s]
        constructor
        · intro h
          cases h
        · rintro ⟨p', h⟩
          have h' : (.resetStart p (.dormant s) : Label) =
              .resetStart p' .terminalKey := Option.some.inj h
          cases h'

/-- On typed PROBE labels the String detector recognizes exactly guide-fork and
terminal-reset faces. This is a label grammar theorem, with no stock enumeration. -/
theorem terminalFork_physicalSpell_iff (t : PhysicalTile 3 Label) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = true ↔
      (∃ p s, t xm = some (.guide p s .fork)) ∧
      (∃ p, t yp = some (.resetStart p .terminalKey)) := by
  have heq : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) =
      (forkPrefix (t xm) && terminalPort (t yp)) := by
    cases hx : t xm <;> cases hy : t yp <;>
      simp only [Tile.Construction.Prefix.InventoryRepair.terminalFork, physicalSpell, hx, hy,
          Option.map_none,
        Option.map_some, forkPrefix, terminalPort] <;> rfl
  rw [heq, Bool.and_eq_true, forkPrefix_iff, terminalPort_iff]

/-- A decision fork is selected precisely when its transition completes with borrow. -/
theorem terminalFork_finalFork_iff (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell (forkTile p s b)) = true ↔
      (step s b).2 = .done true := by
  rw [terminalFork_physicalSpell_iff]
  simp [fork_guide_bond, fork_reset_port]

open Tile.Construction.Prefix.ProbeStore Tile.Construction.Prefix.ProbeNativeReturn

open Tile.Construction.Prefix.ProbeStationShift

theorem noReset_tile2 (d₁ d₂ : Direction 3) (n₁ n₂ : NorthPort) :
    NoReset (tile2 d₁ (.north n₁) d₂ (.north n₂)) := by
  intro e p k
  simp only [tile2]
  split_ifs <;> simp

theorem noReset_reader (p : Parity) (s : State) (b : Bool)
    (r : ReaderRole) : NoReset (rawTile p s b r) := by
  intro e p' k
  cases r <;> simp only [rawTile] <;> split_ifs <;> simp

theorem noReset_return (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (returnTile p s b i) := by
  intro e p' k
  simp only [returnTile]
  split_ifs <;> simp

theorem noReset_shiftedReturn (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : NoReset (shiftedReturnTile p s b i) := by
  intro e p' k
  simp only [shiftedReturnTile]
  split_ifs <;> simp [noReset_return p s b i e p' k]

theorem noReset_shiftedStore (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (shiftedStoreTile p s b q t) := by
  intro e p' k
  simp only [shiftedStoreTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_nativeLo (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReset t) :
    NoReset (nativeLoTile p s b q t) := by
  intro e p' k
  simp only [nativeLoTile]
  split_ifs <;> simp [ht e p' k]

theorem noReset_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReset x.2 := by
  cases p <;>
    simp [rawStorePiece, startTile, startSecondTile, bridgeStartTile,
      northCornerTile, northRunTile, evenTerminal, oddTerminal, noReset_tile2] <;>
    aesop (add safe apply noReset_tile2)

theorem noReset_shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedStorePiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedStorePiece, List.mem_flatMap] at hx
  obtain ⟨⟨q,t⟩, ht, hx⟩ := hx
  have hclean := noReset_shiftedStore p s b q t (noReset_rawStorePiece p s b _ ht)
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_tile2 _ _ _ _
    · exact hclean
  · subst x; exact hclean

theorem noReset_shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedReturnPiece p s b, NoReset x.2 := by
  intro x hx
  simp only [shiftedReturnPiece, List.mem_flatMap] at hx
  obtain ⟨i, _, hx⟩ := hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact noReset_shiftedReturn p s b i
    · exact noReset_tile2 _ _ _ _
  · subst x; exact noReset_shiftedReturn p s b i

theorem noReset_shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ shiftedLoTail p s b, NoReset x.2 := by
  cases p <;> simp [shiftedLoTail, evenLoTail, oddLoTail, noReset_tile2]

/-- Before the final singleton, source roles expose only north/guide labels;
in particular, they cannot carry any typed reset port on the race face. -/
theorem stationPrefix_yp_ne_resetStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPrefix p s b)
    (p' : Parity) (k : ResetKey) : x.2 yp ≠ some (.resetStart p' k) := by
  simp only [stationPrefix, nativePiece, List.mem_append] at hx
  rcases hx with (((hr | hs) | hret) | hlo) | hg
  · simp only [readerPiece, List.mem_map] at hr
    obtain ⟨r, _, rfl⟩ := hr
    exact noReset_reader p s b r yp p' k
  · exact noReset_shiftedStorePiece p s b x hs yp p' k
  · exact noReset_shiftedReturnPiece p s b x hret yp p' k
  · simp only [List.mem_map] at hlo
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := hlo
    exact noReset_nativeLo p s b q t (noReset_shiftedLoTail p s b _ ht) yp p' k
  · simp only [Tile.Construction.Prefix.ProbeGuide.guidePiece, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp only [Tile.Construction.Prefix.ProbeGuide.guideTile]
    split_ifs <;> simp

end Tile.Construction.FrameZero.ProbeSemantics



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.Probe.ForkIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Probe.P5StructuralForkIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.ProbeSemantics

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The terminal successor determines all six source faces, independently
of the predecessor state or input bit. -/
theorem terminal_fork_physical (p : Parity) (s : State) (b : Bool)
    (hn : (step s b).2 = .done true) :
    physicalSpell (forkTile p s b) = sourceFork p := by
  unfold physicalSpell forkTile
  rw [hn]
  cases p <;> funext d
  all_goals
    rcases d with ⟨k, sign⟩
    fin_cases k <;> cases sign <;> rfl

end Tile.Construction.Probe.P5StructuralForkIdentity



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The seam fork of the lane of side `s` (installed in frame `s + 2`) sends `seamLabel s p`
across its output face, and the apex head of the same side and parity carries exactly that
label on the opposite face. Four sides × two parities, decided by the kernel. -/
theorem seamFork_bonds_apexHead (s : Fin 4) (p : Bool) :
    seamFork (s + 2) p (outputDir (s + 2)) = some (seamLabel s p) ∧
      apexHead s p (outputDir (s + 2)).opposite = some (seamLabel s p) := by
  fin_cases s <;> cases p <;> decide +kernel

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ProbeTailApexHeadRace55
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl, hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

theorem label_eq (j : Fin 4) (x : String) :
    Tile.Construction.Frames.Frozen.label j x = x ++ Tile.Construction.Frames.Frozen.suffix j := rfl

/-- Every RACE55 source spelling ends in `e` followed by its side digit (`#side0`, …, `#side3`). -/
theorem spell_tail (g : Tile.Construction.Race.Race55Source.Label) :
    Tile.Construction.Race.Race55Source.spell g =
      (Tile.Construction.Race.Race55Source.baseSpell g.2 ++ "#sid") ++
          ("e" ++ toString g.1.val) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  rw [show "#side" = "#sid" ++ "e" from by decide]
  simp only [String.append_assoc]

theorem side_tail (k : Fin 4) :
    ("e" ++ toString k.val).toList.length = "F2".toList.length ∧
      "e" ++ toString k.val ≠ "F2" := by
  revert k
  decide

/-- A RACE55 spelling framed in a frame other than two is never a seam label. The seam label
ends in `F2`. A frame-zero spelling ends in `e` and a side digit. Frames one and three end in
`F1` and `F3`. -/
theorem framed_spell_ne_seamLabel (j : Fin 4) (hj : j ≠ 2)
    (g : Tile.Construction.Race.Race55Source.Label)
    (s : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.spell g) ≠
        seamLabel s p := by
  intro h
  unfold seamLabel at h
  rw [label_eq, label_eq, show Tile.Construction.Frames.Frozen.suffix 2 = "@" ++
      "F2" from by decide,
    ← String.append_assoc] at h
  match j, hj with
  | 0, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 0 = "" from by decide, String.append_empty,
        spell_tail] at h
    have ht := side_tail g.1
    exact ht.2 (fixed_suffix_inj _ _ _ _ ht.1 h).2
  | 1, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 1 = "@" ++
        "F1" from by decide, ← String.append_assoc] at h
    exact absurd (fixed_suffix_inj _ _ _ _ (by decide) h).2 (by decide)
  | 3, _ =>
    rw [show Tile.Construction.Frames.Frozen.suffix 3 = "@" ++
        "F3" from by decide, ← String.append_assoc] at h
    exact absurd (fixed_suffix_inj _ _ _ _ (by decide) h).2 (by decide)

/-- Every face label of a RACE55 source tile is a RACE55 spelling. -/
theorem race55_face_spell {i : Tile.Construction.Race.Race55Source.Index} {e : Direction 3}
    {l : String}
    (h : Tile.Construction.Race.Race55Source.stringFamily.gen i e = some l) : ∃ g, l =
        Tile.Construction.Race.Race55Source.spell g := by
  change (Tile.Construction.Race.Race55Source.typedTile i e).map
      Tile.Construction.Race.Race55Source.spell = some l at h
  rcases hx : Tile.Construction.Race.Race55Source.typedTile i e with _ | g
  · rw [hx] at h
    cases h
  · rw [hx] at h
    exact ⟨g, (Option.some.inj h).symm⟩

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Family.ProbeTailCensusSeamTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailCensusSeamTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- None of the six inserted seam keys carries the apex receiving label.
This checks the direction convention independently: an inserted key on the
queried output face has the opposite side tag, not the queried side tag. -/
theorem seamFork_apex_receiving_ne (j : Fin 4) (q : Bool)
    (s : Fin 4) (p : Bool) (hj : j ≠ 2) :
    seamFork j q (outputDir (s + 2)).opposite ≠ some (seamLabel s p) := by
  fin_cases j <;> fin_cases s <;> cases q <;> cases p
  all_goals first | exact absurd rfl hj | decide +kernel

end Tile.Construction.Family.ProbeTailCensusSeamTransfer



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

theorem penult_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) : penult (label j ℓ) = some 'F' := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem penult_side (a : String) (j : Fin 4) :
    penult (a ++ ("#side" ++ toString j.val)) = some 'e' := by
  rw [penult_append _ (by fin_cases j <;> decide)]
  fin_cases j <;> rfl

/-- A side-tagged label is not closed. -/
theorem side_not_closed (a : String) (j : Fin 4) :
    ¬ Closed (a ++ ("#side" ++ toString j.val)) := by
  intro h
  have h1 : lastChar (a ++ ("#side" ++ toString j.val)) = some ']' := h
  rw [lastChar_append _ (by fin_cases j <;> decide)] at h1
  revert h1
  fin_cases j <;> decide

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem hprobe_sub : ∀ h ∈ HProbe, h ∈ HP5 := fun _ hp => List.mem_append_left _ hp

/-- **The seam label is in the class.** -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    P5Cls (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  change P5Cls ((Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ++
    Tile.Construction.Frames.Frozen.suffix 2)
  exact ((resetTerminal_headIn p).append _).append _

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem z10b_stock (j' : Fin 4) :
    (Inv.family (.z10b j')).stock = Tile.Construction.FrameZero.Z10BStructural.base.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.FrameZero.Z10BStructural.base).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

theorem race55_stock (j' : Fin 4) :
    (Inv.family (.race55 j')).stock = Tile.Construction.Race.Race55Source.stringFamily.stock.image
        (tile j') := by
  change (if j'.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family j'
            Tile.Construction.Race.Race55Source.stringFamily).stock = _
  by_cases h : j'.val = 0
  · have h0 : j' = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, Tile.Construction.Frames.Frozen.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Race.ApexEdgeFibre
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Tile.Construction.Race.ApexEdgeSep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

end Tile.Construction.Race.ApexEdgeSep

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.FamNativeCentre.Z10BEdgeProof (Head)

section Stem

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Stem

section Q6E

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Q6E

section Race

open Tile.Construction.Intake.TailConcrete (apexTile)

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile parityName)

theorem rlab_eq (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args = "c43-r1-" ++ fam ++ "[" ++
        (String.intercalate "," args ++ "]") := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- The base spelling of a bridge edge, after the stem. -/
theorem baseSpell_apexEdge (p : Bool) (k : Fin 54) :
    Tile.Construction.Race.Race55Source.baseSpell (.apexEdge p k) =
      edgeStem ++ (parityName p ++ ("," ++ (toString k.val ++ "]"))) := by
  simp only [Tile.Construction.Race.Race55Source.baseSpell, rlab_eq, String.intercalate_cons_cons,
    String.intercalate_singleton, edgeStem]
  simp only [String.append_assoc]
  rfl

end Race

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem baseSpell_startEdge (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) =
      "c43-r1-ret[('start',)," ++ (toString k.val ++ "]") := by
  simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain,
      Tile.Construction.Family.FamNativeCentre.rlab_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
        Tile.Construction.Labels.SourceSpell.ChainFamily.tupleText]
  simp only [String.append_assoc]
  rfl

theorem baseSpell_centre : Race55Source.baseSpell .centre = "c43-r1-R5-centre-port[]" := by
  decide

theorem baseSpell_climb : Race55Source.baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

theorem baseSpell_aEntry : Race55Source.baseSpell .aEntry = "c43-r1-ret[A,entry]" := by
  decide

theorem baseSpell_ainEdge0 : Race55Source.baseSpell .ainEdge0 = "c43-r1-ret[('Ain',),0]" := (rfl)

end Tile.Construction.Race.Labels



end

-- source: Tile.Construction.Race.Spell
section

set_option autoImplicit false

namespace Tile.Construction.Race.Spell

open Tile.Construction.Race.Race55Source (BaseLabel parityName)

open Tile.Construction.Race.Labels

/-- A prefix of the first factor survives appending. -/
theorem take_of_eq_append {g P rest : String} (h : g = P ++ rest) (n : Nat)
    (hn : n ≤ P.toList.length) : g.toList.take n = P.toList.take n := by
  rw [h, String.toList_append, List.take_append_of_le_length hn]

theorem take11 (b : BaseLabel) :
    (Race55Source.baseSpell b).toList.take 11 = (cls11 b).toList := by
  cases b with
  | guideFork p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "guide-fork" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | resetTerminal p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "reset-start" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | launchNorth p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "north" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | apexEdge p k =>
    rw [take_of_eq_append (Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge p k) 11
        (by decide)]
    simp only [cls11]; decide
  | centre => rw [baseSpell_centre]; decide
  | climb => rw [baseSpell_climb]; decide
  | startEdge k =>
    rw [take_of_eq_append (baseSpell_startEdge k) 11 (by decide)]
    simp only [cls11]; decide
  | aEntry => rw [baseSpell_aEntry]; decide
  | ainEdge0 => rw [baseSpell_ainEdge0]; decide

/-- Equal spellings have equal constructor heads. -/
theorem cls11_eq {b b' : BaseLabel}
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : cls11 b' = cls11 b := by
  have h11 := congrArg (fun x : String => x.toList.take 11) h
  simp only [take11] at h11
  exact String.toList_injective h11

end Tile.Construction.Race.Spell



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.ProbeTailFSourceTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (Sep HeadIn not_headIn_of_sep)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Adding any suffix preserves the same separating prefix. -/
theorem SepStem.append {H : List String} {s : String} (h : SepStem H s) (t : String) :
    SepStem H (s ++ t) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ t, hp, String.append_assoc ..⟩

/-- A separated prefix excludes the whole query class. -/
theorem SepStem.not_headIn {H : List String} {s : String} (h : SepStem H s) :
    ¬ HeadIn H s := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- Render the normalized sum of source and outer tags; no nonzero-tag premise. -/
theorem render_rotLabel (j : Fin 4) (g : FGlue) :
    render ((FrameAction.standard String).rotLabel j g) =
      g.1 ++ Tile.Construction.Frames.Frozen.suffix (g.2 + j) := by
  change (if (g.2 + j).val = 0 then g.1
      else g.1 ++ "@F" ++ toString (g.2 + j).val) =
    g.1 ++ (if (g.2 + j).val = 0 then "" else "@F" ++ toString (g.2 + j).val)
  by_cases h : (g.2 + j).val = 0 <;>
    simp only [h, ↓reduceIte, String.append_empty, String.append_assoc]

end Tile.Construction.Family.ProbeTailFSourceTransport



end

-- source: Tile.Construction.Family.ProbeTailFSourceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Family.ProbeTailFSourceTransport (SepStem render_rotLabel)

open Tile.Construction.Family.ProbeTailOwnStrings (Unframed lastChar)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Unframed nonclosed source strings never equal a framed closed source
string, even if either normalized frame is zero. -/
theorem unframed_nonclosed_ne (s l : String) (hs : Unframed s)
    (hn : ¬ Closed s) (hl : Closed l) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  by_cases hj : j = 0
  · subst j
    rw [Tile.Construction.Frames.Frozen.label_zero]
    by_cases hk : k = 0
    · subst k
      rw [Tile.Construction.Frames.Frozen.label_zero]
      intro he
      exact hn (by simpa only [he] using hl)
    · exact hs k hk l
  · exact Ne.symm (Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed hj hl hn)

/-- The mixed source invariant excludes arbitrary framed closed head queries. -/
theorem SourceOK.framed_ne {H : List String} {s : String} (hs : SourceOK H s)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix j)).not_headIn
    have hm : HeadIn H (Tile.Construction.Frames.Frozen.label k l) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix k)
    intro he
    apply hn
    change HeadIn H (Tile.Construction.Frames.Frozen.label j s)
    rw [he]
    exact hm
  · exact unframed_nonclosed_ne s l hu hn hl j k

/-- The exact tagged rendering is a frame of the raw first projection, with
source and outer tags normalized together. -/
theorem render_ne {H : List String} (g : FGlue) (hg : SourceOK H g.1)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    render ((FrameAction.standard String).rotLabel j g) ≠
        Tile.Construction.Frames.Frozen.label k l := by
  rw [render_rotLabel]
  exact hg.framed_ne (g.2 + j) k l hl hc

/-- `baseAllows` cannot emit any independently framed closed class label. -/
theorem baseAllows_excludes (H : List String)
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    ¬ Tile.Construction.Labels.LabelOwnershipR1F.baseAllows j d
        (Tile.Construction.Frames.Frozen.label k l) := by
  rintro ⟨g, hg, he⟩
  exact render_ne g (hs _ g hg) j k l hl hc he

/-- Every actual F-family stock face inherits the closed-query exclusion. -/
theorem family_face_excludes (H : List String)
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.OwnedCore.Inv.family (.f j)).stock)
    (d : Direction 3) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    t d ≠ some (Tile.Construction.Frames.Frozen.label k l) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  exact baseAllows_excludes H hs j k d l hl hc
    (Tile.Construction.Labels.LabelOwnershipR1F.base_sound j i d _ hf)

end Tile.Construction.Family.ProbeTailFSourceExclusion



end

-- source: Tile.Construction.Family.ProbeTailFInstalledTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFInstalledTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore (Inv InstInv HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK family_face_excludes)

open Tile.Construction.Family.ApexSeamF0GuideFree (guideLabel oldFork_guide guideLabel_last)

/-- The unchanged guide face of each deletion key is in the PROBE head class. -/
theorem guide_head (p : Bool) : HeadIn HProbe (guideLabel p) := by
  change Tile.Construction.Family.ProbeTailOwnStrings.HeadIn HProbe (guideLabel p)
  cases p <;> exact Tile.Construction.Family.ProbeTailOwnStrings.headIn_of_any (by decide)

/-- Every actual F stock tile survives all deletion keys once the actual source
producers exclude the framed PROBE guide class. -/
theorem family_not_delete6
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t := by
  intro hd
  obtain ⟨k, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mp hd
  apply family_face_excludes HProbe hs j k t ht
    (Tile.Construction.Race.Race55Source.rot k xm) (guideLabel p) (guideLabel_last p) (guide_head p)
  rw [he, oldFork_guide]

/-- Aggregate seam repair is pointwise the identity on the actual F family. -/
theorem family_fixed
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (Inv.family (.f j)).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t = t :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 t
      (family_not_delete6 hs j t ht)

end Tile.Construction.Family.ProbeTailFInstalledTransport



end

-- source: Tile.Construction.Family.ProbeTailFCombinedTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFCombinedTransport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

/-- A producer separated from a larger head list also serves a smaller list. -/
theorem sourceOK_mono {H K : List String} {s : String}
    (hsub : ∀ p ∈ H, p ∈ K) (hs : SourceOK K s) : SourceOK H s := by
  rcases hs with ⟨pre, rest, hp, he⟩ | h
  · exact Or.inl ⟨pre, rest, fun p hm => hp p (hsub p hm), he⟩
  · exact Or.inr h

/-- Source exclusion for the combined heads supplies the guide exclusion
needed to prove exact seam-repair identity on every actual F stock tile. -/
theorem guide_source
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1) :
    ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK HProbe g.1 := by
  intro d g hg
  exact sourceOK_mono
    (fun p hp => List.mem_append_left _ (Tile.Construction.FrameZero.ProbeTailOwnClass.hprobe_sub p
        hp)) (hs d g hg)

end Tile.Construction.Family.ProbeTailFCombinedTransport



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Family.FSideSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- **A framed `OK` spelling is never a framed side-tagged class spelling.** -/
theorem framed_side_ne {s : String} (hs : OK s) (m j : Fin 4) (a : String) (k : Fin 4)
    (hc : Tile.Construction.Family.OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    Tile.Construction.Frames.Frozen.label m s ≠ Tile.Construction.Frames.Frozen.label j
        (a ++ ("#side" ++ toString k.val)) := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix m)).not_headIn
    have hm : Tile.Construction.Family.OwnedCore.HeadIn H
        (Tile.Construction.Frames.Frozen.label j (a ++ ("#side" ++ toString k.val))) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix j)
    intro he
    apply hn
    change Tile.Construction.Family.OwnedCore.HeadIn H (Tile.Construction.Frames.Frozen.label m s)
    rw [he]
    exact hm
  · intro he
    by_cases hm0 : m = 0
    · subst hm0
      rw [Tile.Construction.Frames.Frozen.label_zero] at he
      by_cases hj0 : j = 0
      · subst hj0
        rw [Tile.Construction.Frames.Frozen.label_zero] at he
        exact hn a k he
      · exact hu j hj0 _ he
    · by_cases hj0 : j = 0
      · subst hj0
        rw [Tile.Construction.Frames.Frozen.label_zero] at he
        have h1 := congrArg Tile.Construction.Family.ProbeTailOwnStrings.penult he
        rw [Tile.Construction.Family.ProbeTailOwnStrings.penult_label hm0,
            Tile.Construction.Family.ProbeTailOwnStrings.penult_side] at h1
        exact absurd (Option.some.inj h1) (by decide)
      · have h1 : some (Tile.Construction.Family.ProbeTailOwnStrings.digit m) =
          some (Tile.Construction.Family.ProbeTailOwnStrings.digit j) := by
          rw [← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label
              hm0, ← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label hj0,
            he]
        have hmj := Tile.Construction.Family.ProbeTailOwnStrings.digit_injective hm0 hj0
            (Option.some.inj h1)
        subst hmj
        exact hn a k (Tile.Construction.Frames.Frozen.label_injective m he)

/-- **No installed F frame presents a framed side-tagged class label.** -/
theorem side_absent (j m : Fin 4) (a : String) (k : Fin 4)
    (hc : Tile.Construction.Family.OwnedCore.HeadIn H (a ++ ("#side" ++ toString k.val))) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label m (a ++ ("#side" ++ toString k.val))) := by
  intro x hx d he
  change x ∈ ((Tile.Construction.Family.OwnedCore.Inv.family (.f j)).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock at hx
  rw [Tile.Construction.Family.Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [Tile.Construction.Family.ProbeTailFInstalledTransport.family_fixed
    (Tile.Construction.Family.ProbeTailFCombinedTransport.guide_source
        Tile.Construction.Family.FProbe.f_source_ok) j t ht] at he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨g, hg, hr⟩ := Tile.Construction.Labels.LabelOwnershipR1F.base_sound j i d _ he
  rw [Tile.Construction.Family.ProbeTailFSourceTransport.render_rotLabel] at hr
  exact framed_side_ne (f_side_ok _ g hg) (g.2 + j) m a k hc hr

/-- The terminal seam spelling is in the combined head class. -/
theorem seam_headIn (s : Fin 4) (p : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn H
      (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
          ("#side" ++ toString s.val)) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
    (Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append
        (Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn p) _)
    (fun q hq => List.mem_append_left _ hq)

/-- **No installed F frame presents the RACE55 terminal seam key.** -/
theorem seam_absent (j s : Fin 4) (p : Bool) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h := side_absent j 2 _ s (seam_headIn s p)
  exact h

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Probe.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Receivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv inst Absent Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn Recv)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.FrameZero.ProbeTailOwnBase (oddLaunch evenLaunch)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.StationChain (NonTerm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem repair_mem {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∈
        Tile.Construction.FrameZero.Probe.stationFamily.stock := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

theorem station_base {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Tile.Construction.FrameZero.Core.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))

theorem base_inst_mem_U5 (j : Fin 4) {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    inst j y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hT : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
    rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock]
    exact Finset.mem_image_of_mem _ hy
  exact Tile.Construction.Intake.Stock.seam_mem_U5 hT

theorem stile_mem_U5 (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) :
    stile j a ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (station_base (repair_mem ha))

/-- Every typed PROBE spelling is closed. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) :=
  (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2

theorem reset_closed (g : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Closed (Tile.Construction.Prefix.ProbeResetLN.spell g) :=
  (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped g).2

/-- A frame-zero station tile is the repaired spelling of a typed station role. -/
theorem station_typed {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) := by
  unfold Tile.Construction.FrameZero.Probe.stationFamily
      Tile.Construction.Prefix.ProbeFamily.stringFamily at hy
  rw [Tile.Construction.Family.Family.stock_map, Tile.Construction.Family.Family.stock_map] at hy
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨a, ha, rfl⟩

/-- **Reset pullback**: a frame-zero reset tile is a retained typed role, with its typed port. -/
theorem reset_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) {d : Direction 3} {m : String}
    (hd : y d = some m) :
    ∃ r, Tile.Construction.FrameZero.Probe.keepReset r = true ∧ y =
        Tile.Construction.Prefix.ProbeResetLN.faces r ∧
      ∃ g, Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = some g ∧
        Tile.Construction.Prefix.ProbeResetLN.spell g = m := by
  obtain ⟨r, hk, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock y).mp hy
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨r, hk, rfl, g, hg, he⟩

end Tile.Construction.Probe.Receivers



end

-- source: Tile.Construction.Probe.Terminal
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir)

open Tile.Construction.Probe.TailOwnPlatform (Inv inst Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn installed mem_installed_cases)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- **The installed terminal fork is the seam fork.** -/
theorem terminal_stile (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) :
    stile j a = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q := by
  obtain ⟨⟨⟨p, s, b⟩, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ha
  by_cases hk : k = Tile.Construction.FrameZero.ProbeSemantics.finalForkIndex p s b
  · subst hk
    have hf := Tile.Construction.FrameZero.ProbeSemantics.stationTile_finalFork p s b
    change Tile.Construction.Prefix.ProbeFamily.stationTile _ yp = _ at hq
    rw [hf, Tile.Construction.FrameZero.ProbeSemantics.fork_reset_port] at hq
    have hq' := Option.some.inj hq
    injection hq' with hpq hkey
    subst hpq
    have hdone := (Tile.Construction.FrameZero.ProbeSemantics.resetKey_eq_terminalKey_iff _).mp hkey
    change inst j (Tile.Construction.FrameZero.Probe.repair
      (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationTile _))) = _
    rw [hf, Tile.Construction.FrameZero.Probe.repair,
      if_pos ((Tile.Construction.FrameZero.ProbeSemantics.terminalFork_finalFork_iff p s b).mpr
          hdone),
      P5StructuralForkIdentity.terminal_fork_physical _ _ _ hdone]
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p
  · exfalso
    have hlt : k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length := by
      have hjlt := k.isLt
      change k.val < (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b ++
        [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p s
            b)]).length at hjlt
      have hval : k.val ≠ (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b).length :=
        fun h => hk (Fin.ext h)
      simp only [List.length_append, List.length_singleton] at hjlt
      omega
    have heq : (Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt =
        (Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s b)[k.val]'hlt :=
      List.getElem_append_left (as := Tile.Construction.FrameZero.ProbeSemantics.stationPrefix p s
          b)
        (bs := [(Tile.Checker.TreeStock.pos 31 1 0, Tile.Construction.Prefix.ProbeStation.forkTile p
            s b)]) hlt
    apply Tile.Construction.FrameZero.ProbeSemantics.stationPrefix_yp_ne_resetStart p s b _
      (List.getElem_mem hlt) q .terminalKey
    change ((Tile.Construction.Prefix.ProbeStation.stationPiece p s b)[k.val]'k.isLt).2 yp = _ at hq
    rw [heq] at hq
    exact hq

theorem side_add (j : Fin 4) : j + 2 + 2 = j := by
  revert j
  decide

/-- The seam fork of frame `j` sends `seamLabel (j+2) q` on `outputDir j`. -/
theorem seamFork_output (j : Fin 4) (q : Bool) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j q (outputDir j) =
        some (seamLabel (j + 2) q) := by
  have h := (Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead (j + 2) q).1
  rw [side_add] at h
  exact h

theorem X_eq (s : Fin 4) (p : Bool) :
    X s p = Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val) := rfl

theorem X_not_closed (s : Fin 4) (p : Bool) : ¬ Closed (X s p) := by
  rw [X_eq]
  exact Tile.Construction.Family.ProbeTailOwnStrings.side_not_closed _ s

theorem X_cls (s : Fin 4) (p : Bool) : P5Cls (X s p) := by
  rw [X_eq]
  exact Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append
      (Tile.Construction.FrameZero.ProbeTailOwnClass.resetTerminal_headIn p) _

theorem side_len (k : Fin 4) : ("#side" ++ toString k.val).toList.length = 6 := by
  revert k
  decide

theorem side_inj : ∀ a b : Fin 4, "#side" ++ toString a.val = "#side" ++ toString b.val → a =
    b := by
  decide

/-- A side-zero tagged seam spelling has side zero. -/
theorem X_side0 {s : Fin 4} {p : Bool} {m : String} (h : X s p = m ++ "#side0") : s = 0 := by
  rw [X_eq] at h
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨-, hr⟩ := List.append_inj' ht (by rw [← String.toList_append, side_len]; rfl)
  rw [← String.toList_append] at hr
  exact side_inj s 0 (String.toList_injective hr)

/-- **The spelling is injective at the reset-terminal key.** -/
theorem spell_rt_inj (g : Tile.Construction.Race.Race55Source.Label) (s : Fin 4) (p : Bool)
    (h : Tile.Construction.Race.Race55Source.spell g = X s p) : g = (s, .resetTerminal p) := by
  obtain ⟨s', b⟩ := g
  change Tile.Construction.Race.Race55Source.baseSpell b ++ ("#side" ++ toString s'.val) =
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val) at h
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl, hr⟩ := List.append_inj' ht (by
    rw [← String.toList_append, ← String.toList_append, side_len, side_len])
  rw [← String.toList_append, ← String.toList_append] at hr
  have hs := side_inj s' s (String.toList_injective hr)
  have hb := String.toList_injective hl
  subst hs
  have hc := Tile.Construction.Race.Spell.cls11_eq hb
  cases b with
  | resetTerminal p' =>
    cases p <;> cases p'
    · rfl
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
    · rfl
  | _ => exact absurd hc (by simp only [Tile.Construction.Race.Spell.cls11] <;> decide)

/-- The seam spelling has a head separated from the DELAY deposit query heads. -/
theorem X_head (s : Fin 4) (p : Bool) : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head
    (X s p) := by
  left
  rw [X_eq]
  apply Tile.Construction.Passes.Delay.DepositPrefixForeign.PrefixHead.append
  cases p
  · exact ⟨"c43-r1-reset-start[e,t".toList, by decide, by decide⟩
  · exact ⟨"c43-r1-reset-start[o,t".toList, by decide, by decide⟩

theorem rot_face (s : Fin 4) :
    (Tile.Construction.Race.Race55Source.rot s).symm ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)).symm
      (outputDir (s + 2)).opposite) = ym := by
  revert s
  decide

/-- The native port relation puts the reset-terminal key on `ym` only at the apex head. -/
theorem port_rt_ym {r : Tile.Construction.Race.Race55Source.Role} {d : Direction 3}
    {g : Tile.Construction.Race.Race55Source.BaseLabel}
    (h : Tile.Construction.Race.Race55Source.Port r d g) (p : Bool) (hd : d = ym)
        (hg : g = .resetTerminal p) :
    r = .apex p 0 := by
  cases h with
  | forkGuide p' => cases hg
  | forkReset p' => exact absurd hd (by decide)
  | forkLaunch p' => cases hg
  | apexIn p' k =>
    unfold Tile.Construction.Race.Race55Source.aInLabel at hg
    split at hg
    · next hk =>
      cases hg
      have : k = 0 := Fin.ext hk
      rw [this]
    · cases hg
  | apexOut p' k =>
    unfold Tile.Construction.Race.Race55Source.aOutLabel at hg
    split at hg <;> cases hg
  | claimIn => cases hg
  | claimOut => cases hg
  | startIn k =>
    unfold Tile.Construction.Race.Race55Source.sInLabel at hg
    split at hg <;> cases hg
  | startOut k =>
    unfold Tile.Construction.Race.Race55Source.sOutLabel at hg
    split at hg <;> cases hg
  | ainIn => cases hg
  | ainOut => cases hg

/-- **RACE55, frame two**: the receiver is the apex head. -/
theorem race55_two (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ (Inv.family (.race55 2)).stock)
    (hD : x (outputDir (s + 2)).opposite = some (seamLabel s p)) :
    x = Tile.Construction.FrameZero.ApexSeamRepair.apexHead s p := by
  rw [Tile.Construction.Probe.TailOwnPlatform.race55_stock] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨s', r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hD
  obtain ⟨l, hl, hll⟩ := Option.map_eq_some_iff.mp hD
  have hl2 : l = X s p := Tile.Construction.Frames.Frozen.label_injective 2 hll
  subst hl2
  change (Tile.Construction.Race.Race55Source.typedTile (s', r) _).map
      Tile.Construction.Race.Race55Source.spell = some _ at hl
  obtain ⟨g, hg, hgs⟩ := Option.map_eq_some_iff.mp hl
  have hge := spell_rt_inj g s p hgs
  subst hge
  unfold Tile.Construction.Race.Race55Source.typedTile at hg
  obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.mp hg
  simp only [Prod.mk.injEq] at hbe
  obtain ⟨rfl, rfl⟩ := hbe
  rw [rot_face] at hb
  have hr := port_rt_ym ((Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp hb) p
      rfl rfl
  subst hr
  rfl

/-- **RACE55, other frames**: no receiver. -/
theorem race55_other (j' : Fin 4) (hj : j' ≠ 2) (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ (Inv.family (.race55 j')).stock) (D : Direction 3)
    (hD : x D = some (seamLabel s p)) : False := by
  rw [Tile.Construction.Probe.TailOwnPlatform.race55_stock] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hD
  obtain ⟨l, hl, hll⟩ := Option.map_eq_some_iff.mp hD
  obtain ⟨g, rfl⟩ := Tile.Construction.FrameZero.ApexSeamRepair.race55_face_spell hl
  exact Tile.Construction.FrameZero.ApexSeamRepair.framed_spell_ne_seamLabel j' hj g s p hll

/-- A framed class label of a frozen-frame family is read in frame two, on the turned face. -/
theorem frame_two {F0 : Tile.Construction.Family.Family String}
    (hcls : Tile.Construction.FrameZero.ProbeTailOwnFibre.ClassShaped F0 P5Cls)
    {j' : Fin 4} {y : PhysicalTile 3 String} (hy : y ∈ F0.stock) {D : Direction 3}
    {s : Fin 4} {p : Bool} (h : Tile.Construction.Frames.Frozen.tile j' y D =
        some (seamLabel s p)) :
    j' = 2 ∧ y ((turn 2).symm D) = some (X s p) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases h0 : j' = 0
  · subst h0
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hc : P5Cls m := by
        rw [hml]; exact Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn s p
    exact absurd hml (hcls y hy _ m hm hc 2 (by decide) (X s p))
  · have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h1 : some (Tile.Construction.Family.ProbeTailOwnStrings.digit j') =
        some (Tile.Construction.Family.ProbeTailOwnStrings.digit 2) := by
      rw [← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label h0
          m, ← Tile.Construction.Family.ProbeTailOwnStrings.lastChar_label h2 (X s p),
        hml]
      rfl
    have hj := Tile.Construction.Family.ProbeTailOwnStrings.digit_injective h0 h2
        (Option.some.inj h1)
    subst hj
    have hmX : m = X s p := Tile.Construction.Frames.Frozen.label_injective 2 hml
    subst hmX
    exact ⟨rfl, hm⟩

/-- A repaired face is the source face, or the side-zero tag on `yp`. -/
theorem repair_face_yp (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ (d = yp ∧ ∃ ℓ0, ℓ = ℓ0 ++ "#side0") := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h with hd
    · obtain ⟨ℓ0, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨hd, ℓ0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

theorem recv_face_ne_yp : (turn 2).symm (outputDir (0 + 2)).opposite ≠ yp := by decide

/-- No frame-zero PROBE station carries the seam spelling on the frame-two receiving face. -/
theorem station_no {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (s : Fin 4) (p : Bool) (h : y ((turn 2).symm (outputDir (s + 2)).opposite) = some (X s p)) :
    False := by
  obtain ⟨a, -, rfl⟩ := Tile.Construction.Probe.Receivers.station_typed hy
  rcases repair_face_yp _ _ _ h with h' | ⟨hd, ℓ0, hℓ⟩
  · obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp h'
    exact X_not_closed s p (hl ▸ Tile.Construction.Probe.Receivers.probe_closed l)
  · have hs := X_side0 hℓ
    subst hs
    exact recv_face_ne_yp hd

/-- No retained PROBE reset role carries the seam spelling. -/
theorem reset_no {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.resetFamily.stock)
    {d : Direction 3} (s : Fin 4) (p : Bool) (h : y d = some (X s p)) : False := by
  obtain ⟨r, -, -, g, -, hg⟩ := Tile.Construction.Probe.Receivers.reset_pull hy h
  exact X_not_closed s p (hg ▸ Tile.Construction.Probe.Receivers.reset_closed g)

theorem launch_no (s : Fin 4) (p : Bool) (l : Label) : X s p ≠ labelSpell l := by
  intro h
  exact X_not_closed s p (h ▸ Tile.Construction.Probe.Receivers.probe_closed l)

set_option linter.constructorNameAsVariable false in
/-- **The U5 receiver of the terminal seam key is the apex head.** -/
theorem seam_receiver (s : Fin 4) (p : Bool) {x : PhysicalTile 3 String}
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hD : x (outputDir (s + 2)).opposite = some (seamLabel s p)) :
    x = Tile.Construction.FrameZero.ApexSeamRepair.apexHead s p := by
  obtain ⟨k, hk⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  have hk' : x ∈ (installed (Inv.family k)).stock := hk
  by_cases ho : Owner k
  · rcases mem_installed_cases hk' with ⟨hold, -⟩ | ⟨j'', q, hj'', rfl, -⟩
    · cases k with
      | z10b j' =>
        exfalso
        rw [Tile.Construction.Probe.TailOwnPlatform.z10b_stock] at hold
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
        obtain ⟨rfl, hy2⟩ := frame_two Tile.Construction.FrameZero.ProbeTailOwnBase.classShaped_base
            hy hD
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem _ (X s p) (X_cls s p) y
            (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hy2⟩) with h | h | ⟨-, -, hl⟩
        · exact station_no h s p hy2
        · exact reset_no h s p hy2
        · exact launch_no s p _ hl
      | q6e j' =>
        exfalso
        rw [Tile.Construction.Probe.TailOwnPlatform.q6e_stock] at hold
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
        obtain ⟨rfl, hy2⟩ :=
            frame_two (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e P5Cls) hy hD
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem _ (X s p) (X_cls s p) y
            (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hy2⟩) with h | h | ⟨-, -, hl⟩
        · exact station_no h s p hy2
        · exact reset_no h s p hy2
        · exact launch_no s p _ hl
      | race55 j' =>
        by_cases hj : j' = 2
        · subst hj
          exact race55_two s p hold hD
        · exact (race55_other j' hj s p hold _ hD).elim
      | f j' => exact absurd hD (Tile.Construction.Family.FSide.seam_absent j' s p x hk _)
      | _ => exact (ho : False).elim
    · exact absurd hD
        (Tile.Construction.Family.ProbeTailCensusSeamTransfer.seamFork_apex_receiving_ne j'' q s p
        hj'')
  · exact absurd hD
      (Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k ho _
          (Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn s p) x hk _)

/-- **The whole-U* receiver of the terminal port of a PROBE station is the apex head.** -/
theorem star_seam_receiver_proof (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock)
    (hD : u (outputDir j).opposite = some (seamLabel (j + 2) q)) :
    u = Tile.Construction.FrameZero.ApexSeamRepair.apexHead (j + 2) q := by
  have hy0 : stile j a (outputDir j) = some (Tile.Construction.Frames.Frozen.label 2
      (X (j + 2) q)) := by
    rw [terminal_stile j ha hq, seamFork_output]
    rfl
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨hold, _⟩ | hnew
  · apply seam_receiver (j + 2) q hold
    rw [side_add]
    exact hD
  · exact absurd hD (Tile.Construction.Prefix.WorkingResetContact.N_no_head (X_head (j + 2) q) 2
      (stile j a)
      (Tile.Construction.Probe.Receivers.stile_mem_U5 j ha) (outputDir j) hy0 u hnew _)

end Tile.Construction.Probe.Terminal



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.Terminal in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.EvenSourceLabels (Closed) in
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir) in
open Tile.Construction.Probe.TailOwnPlatform (Inv inst Owner) in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn installed) in
open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls) in
open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell) in
open Tile.Construction.Probe.StationFaces (TS) in
open Tile.Construction.Probe.Receivers (stile) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
theorem solution :
    ∀ (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock)
    (hD : u (outputDir j).opposite = some (seamLabel (j + 2) q)),
    u = Tile.Construction.FrameZero.ApexSeamRepair.apexHead (j + 2) q :=
  @Tile.Construction.Probe.Terminal.star_seam_receiver_proof
end
