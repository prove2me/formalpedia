-- Prove2me | solution 1 for Tile.Construction.Travel.TrvComponentOrient.route_cases
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:32:15.36757+00:00
-- url     : https://prove2.me/submissions/54686a85-e6e0-4717-8d6c-d7cd037cd17e

import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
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
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Init.Tactics
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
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
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.IntervalCases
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

theorem serialPiece_relabel (g : RL → String) (xs : List Pt) (producer : Pt) (incoming : RL)
    (edge : ℕ → RL) (finalPort : Option (Direction 3 × RL)) :
    Tile.Construction.Travel.TrvRoute.serialPiece xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) =
      (serialPieceRL xs producer incoming edge finalPort).map (relabelMove g) := by
  simp only [Tile.Construction.Travel.TrvRoute.serialPiece, serialPieceRL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Travel.TrvRoute.serialTile, serialTileRL, relabel]
  split_ifs with h1 h2 h3 <;> try rfl
  all_goals (cases finalPort <;> simp_all <;> split_ifs <;> rfl)

/-- **The source route is the spelled mirror.** -/
theorem routePiece_eqRL (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 =
      (routePieceRL n0).map (relabelMove (spellRL p k)) := by
  have hs : ∀ (xs : List Pt) (pr : Pt) (inc : RL) (ed : ℕ → RL) (d : Direction 3) (l : RL),
      Tile.Construction.Travel.TrvRoute.serialPiece xs pr (spellRL p k inc)
        (spellRL p k ∘ ed) (some (d, spellRL p k l)) =
      (serialPieceRL xs pr inc ed (some (d, l))).map (relabelMove (spellRL p k)) :=
    fun xs pr inc ed d l => serialPiece_relabel (spellRL p k) xs pr inc ed (some (d, l))
  have hw : ∀ x, Tile.Construction.Travel.TrvRoute.westPiece p k x =
      (westPieceRL x).map (relabelMove (spellRL p k)) := by
    intro x
    simp only [Tile.Construction.Travel.TrvRoute.westPiece, westPieceRL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.westTile, westTileRL, relabel]
    split_ifs <;> rfl
  have hseg : ∀ f j, Tile.Construction.Travel.TrvRoute.segmentPiece p k f j =
      (segmentPieceRL f j).map (relabelMove (spellRL p k)) := by
    intro f j
    simp only [Tile.Construction.Travel.TrvRoute.segmentPiece, segmentPieceRL,
      Tile.Construction.Travel.TrvRoute.lowerPiece, lowerPieceRL, List.map_append, hw]
    rw [← hs]
    congr 2
    simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.middleForkTile, middleForkTileRL, relabel]
    split_ifs <;> rfl
  have hfork : Tile.Construction.Travel.TrvRoute.tailForkTile p k =
      relabel (spellRL p k) tailForkTileRL := by
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.tailForkTile, tailForkTileRL, relabel]
    split_ifs <;> rfl
  simp only [Tile.Construction.Travel.TrvRoute.routePiece, routePieceRL, List.map_append,
    List.map_flatMap, hseg, Tile.Construction.Travel.TrvRoute.tailPiece, tailPieceRL,
    Tile.Construction.Travel.TrvRoute.headPiece, headPieceRL, hfork, List.map_cons,
    List.map_nil, relabelMove]
  rw [← hs, ← hs]
  rfl

theorem moveEqB_sound {a b : Position 3 × PhysicalTile 3 RL} (h : moveEqB a b = true) :
    a = b := by
  simp only [moveEqB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · funext e
    simpa using h3 e (mem_dirs e)

theorem movesEqB_sound : ∀ {A B : List (Position 3 × PhysicalTile 3 RL)},
    movesEqB A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [movesEqB, Bool.and_eq_true] at h
    rw [moveEqB_sound h.1, movesEqB_sound h.2]
  | [], _ :: _, h => by simp [movesEqB] at h
  | _ :: _, [], h => by simp [movesEqB] at h

theorem routeRL_0 : movesEqB (routePieceRL 0) (outRouteRL 0) = true := by decide +kernel

theorem routeRL_1 : movesEqB (routePieceRL 1) (outRouteRL 1) = true := by decide +kernel

theorem routeRL_2 : movesEqB (routePieceRL 2) (outRouteRL 2) = true := by decide +kernel

theorem routeRL_3 : movesEqB (routePieceRL 3) (outRouteRL 3) = true := by decide +kernel

theorem routeRL_4 : movesEqB (routePieceRL 4) (outRouteRL 4) = true := by decide +kernel

/-- **The source route mirror is the keyed return** for all five source
lengths. -/
theorem routeRL_eq_out (n0 : Fin 5) : routePieceRL n0 = outRouteRL n0.val := by
  apply movesEqB_sound
  fin_cases n0
  · exact routeRL_0
  · exact routeRL_1
  · exact routeRL_2
  · exact routeRL_3
  · exact routeRL_4

/-- **Every source route is `trvRoute`**: `Tile.Construction.Travel.TrvRoute.routePiece p k n0`
is the keyed return over `n0 + 1` stations, spelled. -/
theorem routePiece_eq_trvRoute (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 = trvRoute p k n0.val := by
  rw [routePiece_eqRL, routeRL_eq_out]
  rfl

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute routePiece_eq_trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

/-- Every entry of the fixed reference pieces is a role (one kernel check). -/
theorem pieces_roles_check :
    (pieces.all fun y => match y.2 with | .role _ => true | _ => false) = true := by
  decide +kernel

theorem pieces_role (y : Tile.Construction.Passes.Out.BtermLiftJ.Pt × RT) (hy : y ∈ pieces) : ∃ r,
    y.2 = .role r := by
  have := List.all_eq_true.mp pieces_roles_check y hy
  rcases hr : y.2 with r | _ | _
  · exact ⟨r, rfl⟩
  all_goals (rw [hr] at this; cases this)

theorem segsM_mem (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ segsM m) :
    ∃ y ∈ segPiece .middle, ∃ s, x = toMove s y := by
  induction m with
  | zero => simp [segsM] at hx
  | succ m ih =>
    simp only [segsM, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact ⟨y, hy, _, rfl⟩
    · exact ih hx

theorem bodyM_role (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ bodyM m) :
    ∃ r, x.2 = sourceFaces r := by
  have key : ∀ y ∈ pieces, ∀ s, ∃ r, (toMove s y).2 = sourceFaces r := by
    intro y hy s
    obtain ⟨r, hr⟩ := pieces_role y hy
    exact ⟨r, by simp only [toMove, hr, tileOf]⟩
  simp only [bodyM, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx | ⟨y, hy, rfl⟩
  · exact key y (by simp [pieces, hy]) _
  · exact key y (by simp [pieces, hy]) _
  · obtain ⟨y, hy, s, rfl⟩ := segsM_mem m x hx
    exact key y (by simp [pieces, hy]) s
  · exact key y (by simp [pieces, hy]) _

theorem roleTile_eq (p : Parity) (k : Key) (r : Role) :
    relabel (spellRL p k) (relabel portRL (sourceFaces r)) = roleTile p k r := by
  rw [relabel_relabel]
  rfl

/-- Every tile of a TRAVEL keyed route piece is a reset-tail head or a role tile. -/
theorem route_mem_cases (p : Parity) (k : Key) (n0 : Fin 5) (q : Position 3)
    (t : PhysicalTile 3 String) (h : (q, t) ∈ Tile.Construction.Travel.TrvRoute.routePiece p k n0) :
    (∃ r, t = roleTile p k r) ∨ t = tail0Tile p k := by
  rw [routePiece_eq_trvRoute] at h
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
  have ht : t = relabel (spellRL p k) y.2 := (congrArg Prod.snd hxy).symm
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inr ht
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, hr⟩ := bodyM_role _ z hz
    left
    refine ⟨r, ?_⟩
    rw [ht]
    simp only [relabelMove]
    rw [hr, roleTile_eq]

theorem routeTile_cases (i : Tile.Construction.Travel.TrvRoute.RouteIndex) :
    (∃ p k r, Tile.Construction.Travel.TrvRoute.routeTile i = roleTile p k r) ∨
      (∃ p k, Tile.Construction.Travel.TrvRoute.routeTile i = tail0Tile p k) := by
  obtain ⟨x, j⟩ := i
  have hx : ((Tile.Construction.Travel.TrvRoute.routePiece x.1 x.2.1 x.2.2)[j.val]'j.isLt) ∈
      Tile.Construction.Travel.TrvRoute.routePiece x.1 x.2.1 x.2.2 := List.getElem_mem j.isLt
  rcases route_mem_cases x.1 x.2.1 x.2.2 _ _ hx with ⟨r, hr⟩ | h
  · exact Or.inl ⟨x.1, x.2.1, r, hr⟩
  · exact Or.inr ⟨x.1, x.2.1, h⟩

/-- Every tile of the TRAVEL keyed routes is a reset-tail head or a role tile. -/
theorem route_cases_proof (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvRoute.routeFamily.stock) :
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact routeTile_cases i

end Tile.Construction.Travel.TrvComponentOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvComponentOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State written) in
open Tile.Construction.Travel.TrvKey (Key keyName) in
open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase) in
open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute) in
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab) in
open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh) in
open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot) in
open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr) in
theorem solution :
    ∀ (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvRoute.routeFamily.stock),
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) :=
  @Tile.Construction.Travel.TrvComponentOrient.route_cases_proof
end
