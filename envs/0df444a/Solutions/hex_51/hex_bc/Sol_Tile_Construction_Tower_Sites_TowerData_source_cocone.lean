-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.source_cocone
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:49:24.98253+00:00
-- url     : https://prove2.me/submissions/d65bfcc6-13b4-4284-a9ea-4651de55540a

import Definitions.hex_0b.hex_e4.Def_Tile_Construction_Tower_Records
import Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Tactic.Tauto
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
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem WordVersion.reindex_comp (f g : Nat → Nat) (word : WordVersion) :
    word.reindex (g ∘ f) = (word.reindex f).reindex g := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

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

-- source: Tile.Construction.Tower.LineageTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

/-- Reindexing only changes the two rooted references, not native moves. -/
theorem dispatchRoot_comp (f g : Nat → Nat) (root : Dispatch.Root) :
    dispatchRoot (g ∘ f) root = dispatchRoot g (dispatchRoot f root) := by
  cases root <;> cases_type* WordVersion <;> cases_type* EntryRef <;> rfl

theorem outgoingPiece_comp (f g : Nat → Nat) (piece :
    Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outgoingPiece (g ∘ f) piece = outgoingPiece g (outgoingPiece f piece) := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_comp (f g : Nat → Nat) (piece : Dispatch.SourcePiece) :
    dispatchPiece (g ∘ f) piece = dispatchPiece g (dispatchPiece f piece) := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem pendingOut_iff (f : Nat → Nat)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    PendingOutgoing f a b ↔
      (∃ v : OutView,
        outView a.source = some v ∧
        outView b.source = some (outViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      (a.source.moves a.frame.turn).take (a.index.val + 1) =
        (b.source.moves b.frame.turn).take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, fa, fca, nwa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, fb, fcb, nwb, ib, chb, ceb⟩
  -- Eliminate non-station sources before splitting the other source.
  -- Only the station/station leaf needs tuple injectivity.
  cases sa <;> try (solve | simp only [PendingOutgoing,outView,reduceCtorEq,
    false_and,and_false,exists_false])
  all_goals cases sb <;>
    simp [PendingOutgoing, outView, outViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem pendingDisp_iff (f : Nat → Nat)
    (a b : Dispatch.Occurrence) :
    PendingDispatch f a b ↔
      (∃ v : DispView,
        dispView a.source = some v ∧
        dispView b.source = some (dispViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      a.source.moves.take (a.index.val + 1) =
        b.source.moves.take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, ib, chb, ceb⟩
  cases sa <;> cases sb <;>
    simp [PendingDispatch, dispView, dispViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem outView_piece (f : Nat → Nat)
    (p : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outView (outgoingPiece f p) =
      (outView p).map (outViewReindex f) := by
  cases p <;> rfl

theorem dispView_piece (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    dispView (dispatchPiece f p) =
      (dispView p).map (dispViewReindex f) := by
  cases p <;> rfl

theorem outViewReindex_comp (f g : Nat → Nat) (v : OutView) :
    outViewReindex (g ∘ f) v = outViewReindex g (outViewReindex f v) := by
  rcases v with ⟨word,rest⟩
  simp only [outViewReindex, WordVersion.reindex_comp]

theorem dispViewReindex_comp (f g : Nat → Nat) (v : DispView) :
    dispViewReindex (g ∘ f) v = dispViewReindex g (dispViewReindex f v) := by
  rcases v with ⟨root,rest⟩
  simp only [dispViewReindex, dispatchRoot_comp]

theorem ref_option_comp (f g : Nat → Nat) (o : Option EntryRef) :
    (o.map (EntryRef.reindex f)).map (EntryRef.reindex g) =
      o.map (EntryRef.reindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some r => simp [EntryRef.reindex_comp]

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

end RecordTransport

end

end Tile.Construction.Tower.LineageTransport



end

-- source: Tile.Construction.Tower.Rigid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.LineageTransport

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem isOutStation_of_view {p : SourcePiece} (h : (outView p).isSome = true) :
    IsOutStation p := by
  cases p <;> first | trivial | (simp [outView] at h)

theorem isCbpStation_of_view {p : Dispatch.SourcePiece} (h : (dispView p).isSome = true) :
    IsCbpStation p := by
  cases p <;> first | trivial | (simp [dispView] at h)

theorem pendingOutgoing_unbound {f : ℕ → ℕ} {r r' : Occurrence}
    (h : SourceTransport.PendingOutgoing f r r') :
    (r.choice = none ∧ IsOutStation r.source) ∧ (r'.choice = none ∧ IsOutStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingOut_iff f r r').mp h
  exact ⟨⟨hc,isOutStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isOutStation_of_view (by rw [hb]; rfl)⟩⟩

theorem pendingDispatch_unbound {f : ℕ → ℕ} {r r' : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f r r') :
    (r.choice = none ∧ IsCbpStation r.source) ∧ (r'.choice = none ∧ IsCbpStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingDisp_iff f r r').mp h
  exact ⟨⟨hc,isCbpStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isCbpStation_of_view (by rw [hb]; rfl)⟩⟩

theorem selectStationRole_ext {r s : SelectStationRole} (hw : r.word = s.word)
    (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (hc : r.column.val = s.column.val)
    (hsl : r.slot.val = s.slot.val) (hst : r.trace.state = s.trace.state)
    (hwp : r.trace.writtenPrefix = s.trace.writtenPrefix) (hrow : r.trace.row = s.trace.row) :
    r = s := by
  rcases r with ⟨w,sd,od,c,⟨wp,st,path,row,rm,se,re⟩,sl,fr,fe⟩
  rcases s with ⟨w',sd',od',c',⟨wp',st',path',row',rm',se',re'⟩,sl',fr',fe'⟩
  simp only at hw hs ho hf hc hsl hst hwp hrow
  subst hw hs ho hf hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : sl = sl' := Fin.ext hsl
  subst e2
  rfl

theorem selectReturnRole_ext {r s : SelectReturnRole} (hw : r.word = s.word) (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (he : r.extra = s.extra)
    (hi : r.index.val = s.index.val) (hc : r.exit.column.val = s.exit.column.val)
    (hk : r.exit.key = s.exit.key) (hst : r.exit.trace.state = s.exit.trace.state)
    (hwp : r.exit.trace.writtenPrefix = s.exit.trace.writtenPrefix)
    (hrow : r.exit.trace.row = s.exit.trace.row) : r = s := by
  rcases r with ⟨w,sd,od,fr,fe,⟨c,fin,⟨wp,st,path,row,rm,se,re⟩,key,live⟩,ex,idx⟩
  rcases s with ⟨w',sd',od',fr',fe',⟨c',fin',⟨wp',st',path',row',rm',se',re'⟩,key',live'⟩,ex',idx'⟩
  simp only at hw hs ho hf he hi hc hk hst hwp hrow
  subst hw hs ho hf he hk hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : idx = idx' := Fin.ext hi
  subst e2
  rfl

theorem receiverIndex_inj {context : ReceiverContext code} {r s : ReceiverRole hcode hseed context}
    (h : SourceTransport.receiverIndex r = SourceTransport.receiverIndex s) : r = s := by
  cases r <;> cases s <;> simp only [SourceTransport.receiverIndex,Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (obtain ⟨-,h1,h2⟩ := h
       have e := Fin.ext h1
       subst e
       rw [Fin.ext h2])
    | (obtain ⟨-,-,h2⟩ := h
       rw [Fin.ext h2])
    | (simp at h)

theorem strict {f : ℕ → ℕ} {a b : AuthSource code hcode hseed} (hu : ¬ Unbound a)
    (h : SourceTransport.Source f a b) : b = AuthSource.reindex f a := by
  cases a with
  | receiver c r =>
    cases b with
    | receiver c' r' =>
      obtain ⟨hc,hi⟩ := h
      subst hc
      exact congrArg _ (receiverIndex_inj (hi.trans (ReceiverRole.reindex_index f c r).symm))
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
      cases choice with
      | none => exact (hu rfl).elim
      | some ref =>
        obtain ⟨hnc,hrow⟩ := hrest
        subst hnc
        change _ = AuthSource.selectStation (SelectStationRole.reindex f role)
            (some (ref.reindex f))
        rw [selectStationRole_ext (r := role') (s := SelectStationRole.reindex f role)
          hw hs ho hf hc hsl hst hwp hrow]
    | _ => exact h.elim
  | selectReturn role choice =>
    cases b with
    | selectReturn role' choice' =>
      obtain ⟨⟨hw,hs,ho,hf,he,hi,hc,hk,hst,hwp,hrow⟩,hch⟩ := h
      subst hch
      change _ = AuthSource.selectReturn (SelectReturnRole.reindex f role) (choice.reindex f)
      rw [selectReturnRole_ext (r := role') (s := SelectReturnRole.reindex f role)
        hw hs ho hf he hi hc hk hst hwp hrow]
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      obtain ⟨href,hpar,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.dispatch (dispatchOccurrence_ext href hpar hst.1 hidx hst.2)
      · exact (hu (pendingDispatch_unbound hp).1).elim
    | _ => exact h.elim
  | outgoing r =>
    cases b with
    | outgoing r' =>
      obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.outgoing (outgoingOccurrence_ext href hpar hst.1 hfr hidx hst.2)
      · exact (hu (pendingOutgoing_unbound hp).1).elim
    | _ => exact h.elim

theorem reindex_comp_bound (f g : ℕ → ℕ) {a : AuthSource code hcode hseed} (hu : ¬ Unbound a) :
    AuthSource.reindex g (AuthSource.reindex f a) = AuthSource.reindex (g ∘ f) a :=
  strict hu (source_comp f g a _ _ (source_reindex f a) (source_reindex g _))

theorem outgoing_factor {f g : ℕ → ℕ} {a b : Occurrence} (h : SourceTransport.Outgoing f a b) :
    SourceTransport.Outgoing g b (outgoingReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.outgoingPiece (g ∘ f) a.source = _
      rw [hst.1,outgoingPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingOut_iff f a b).mp hp
    refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inr ((pendingOut_iff g b _).mpr
        ⟨⟨outViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change outView (SourceTransport.outgoingPiece (g ∘ f) a.source) = _
      rw [outView_piece,ha,Option.map_some,outViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = ((SourceTransport.outgoingPiece (g ∘ f) a.source).moves a.frame.turn).take
        (a.index.val+1)
      rw [outgoing_moves_reindex]

theorem dispatching_factor {f g : ℕ → ℕ} {a b : Dispatch.Occurrence}
    (h : SourceTransport.Dispatching f a b) :
    SourceTransport.Dispatching g b (dispatchReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.dispatchPiece (g ∘ f) a.source = _
      rw [hst.1,dispatchPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingDisp_iff f a b).mp hp
    refine ⟨?_,?_,hidx.symm,Or.inr ((pendingDisp_iff g b _).mpr
        ⟨⟨dispViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change dispView (SourceTransport.dispatchPiece (g ∘ f) a.source) = _
      rw [dispView_piece,ha,Option.map_some,dispViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = (SourceTransport.dispatchPiece (g ∘ f) a.source).moves.take (a.index.val+1)
      rw [dispatch_moves_reindex]

theorem selecting_factor {f g : ℕ → ℕ} {a b : SelectStationRole} {c0 c1 : Option EntryRef}
    (h : SourceTransport.Selecting f a b c0 c1) :
    SourceTransport.Selecting g b (SelectStationRole.reindex (g ∘ f) a) c1
      (c0.map (EntryRef.reindex (g ∘ f))) := by
  obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
  refine ⟨?_,hs.symm,ho.symm,hf.symm,hc.symm,hsl.symm,hst.symm,hwp.symm,?_⟩
  · change a.word.reindex (g ∘ f) = _
    rw [hw,WordVersion.reindex_comp]
  · cases c0 with
    | none =>
      obtain ⟨rfl,hp⟩ := hrest
      exact ⟨rfl,hp.symm⟩
    | some ref =>
      obtain ⟨rfl,hrow⟩ := hrest
      exact ⟨by rw [Option.map_some,EntryRef.reindex_comp],hrow.symm⟩

/-- Every transport step factors through the reindex of its source. -/
theorem factor {f g : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) :
    SourceTransport.Source g b (AuthSource.reindex (g ∘ f) a) := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' => exact outgoing_factor h
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' => exact dispatching_factor h
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' => exact selecting_factor h
    | _ => exact h.elim
  | receiver c r =>
    have hu : ¬ Unbound (AuthSource.receiver c r : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _
  | selectReturn role choice =>
    have hu : ¬ Unbound (AuthSource.selectReturn role choice : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _

namespace TowerData

variable (T : TowerData code hcode hseed)

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms strict

open Tile.Construction.Tower.Sites in
#print axioms factor

open Tile.Construction.Tower.Sites in
#print axioms reindex_comp_bound

open Tile.Construction.Tower.Sites in
#print axioms TowerData.lvl_edge_unbound



end

-- source: Tile.Construction.Tower.Embedding
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

end Factor

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- Canonical snapshot sources receive the actual source of any stage. -/
theorem source_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    SourceTransport.Source (T.g n) (T.reg n o)
      (AuthSource.reindex (T.g s) (T.reg s q)) := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := T.source_iter n k o
    rw [T.iter_occ_of_pos n k hp] at hs
    have hc := source_comp (T.iter n k).history.rankMap (T.g (n+k)) _ _ _ hs
      (source_reindex (T.g (n+k)) (T.reg (n+k) q))
    rw [T.g_iter] at hc
    exact hc
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := T.source_iter s k q
    rw [T.iter_occ_of_pos s k hp.symm] at hs
    have hc := factor (g := T.g (s+k)) hs
    rw [T.g_iter] at hc
    exact hc

theorem source_cocone_proof (n : Nat) (o : T.Occ n) :
    SourceTransport.Source (T.g n) (T.reg n o) (T.regL (T.occL n o)).source := by
  change SourceTransport.Source _ _
    (AuthSource.reindex (T.g (T.NY (T.occL n o))) (T.reg _ (T.XY (T.occL n o))))
  apply T.source_span
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

end TowerData

end

end Tile.Construction.Tower.Sites




end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Tower.RecordReindex in
open Tile.Construction.Tower.RecipeReindex in
open Tile.Construction.Tower.HseKeptMaterials in
open Tile.Construction.Tower.LineageTransport in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) (n : Nat) (o : T.Occ n),
    SourceTransport.Source (T.g n) (T.reg n o) (T.regL (T.occL n o)).source :=
  @Tile.Construction.Tower.Sites.TowerData.source_cocone_proof
end
