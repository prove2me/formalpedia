-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:33:27.674937+00:00
-- url     : https://prove2.me/submissions/4b4f08d7-531b-41ce-92fc-fd2b2ed008f3

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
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

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

theorem serialPiece_eq (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) :
    Tile.Construction.Passes.Lift.Lft1Route.serialPiece xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) =
      (serialPieceR xs producer incoming edge finalPort).map (relabelMove g) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.serialPiece, serialPieceR, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Route.serialTile, serialTileR, relabel]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem tailPiece_eq (p : Parity) (k : RouteKey) (x : Int) :
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece p k x =
      (tailPieceR x).map (relabelMove (spellR p k)) := by
  rw [tailPieceR, ← serialPiece_eq]; rfl

theorem headPiece_eq (p : Parity) (k : RouteKey) :
    Tile.Construction.Passes.Lift.Lft1Route.headPiece p k =
      headPieceR.map (relabelMove (spellR p k)) := by
  rw [headPieceR, ← serialPiece_eq]; rfl

theorem tailForkTile_eq (p : Parity) (k : RouteKey) :
    Tile.Construction.Passes.Lift.Lft1Route.tailForkTile p k =
        relabel (spellR p k) tailForkTileR := by
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Route.tailForkTile, tailForkTileR, relabel]
  split_ifs <;> rfl

end Mirror

section Shear

variable (base : LR → String)

theorem crossedGlue_relabelR (a : MoveR) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellWR base) a) up =
      spellWR base (crossedGlueR a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueR, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabelR (a : MoveR) (c : LR) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellWR base) a)
        (spellWR base c) up = relabelMove (spellWR base) (beforeBridgeR a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeR, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceR, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabelR (a : MoveR) (c : LR) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellWR base) a)
        (spellWR base c) up = relabelMove (spellWR base) (afterBridgeR a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeR, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceR, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabelR (a b : MoveR) (c : LR) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellWR base) a)
        (relabelMove (spellWR base) b) (spellWR base c) up =
      (bridgeMovesR a b c up).map (relabelMove (spellWR base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesR, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileR, relabel]
  split_ifs <;> rfl

theorem shearGo_relabelR : ∀ (L : List MoveR) (o sp : MoveR),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) sp) (L.map (relabelMove (spellWR base))) =
      (shearGoR o sp L).map (relabelMove (spellWR base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) cur) = crossesUpR o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellWR base) o)
        (relabelMove (spellWR base) cur) = crossesDownR o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellWR base) cur) =
        relabelMove (spellWR base) (shiftedR cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoR, hup, hdn,
        hsh,
      crossedGlue_relabelR]
    split_ifs
    · rw [beforeBridge_relabelR, bridgeMoves_relabelR, afterBridge_relabelR,
        shearGo_relabelR rest cur]
      simp
    · rw [beforeBridge_relabelR, bridgeMoves_relabelR, afterBridge_relabelR,
        shearGo_relabelR rest cur]
      simp
    · rw [shearGo_relabelR rest cur]
      simp

/-- **The shear commutes with the route spelling.** -/
theorem shearMoves_relabelR (L : List MoveR) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellWR base))) =
      (shearMovesR L).map (relabelMove (spellWR base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesR]
    exact shearGo_relabelR base rest first (shiftedR first)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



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

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Construction.Passes.Lift.Lft1Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (pos_apply0 pos_apply1 pos_apply2)

theorem toward_sx (d : ℤ) (a b : Pt) : toward (sx d a) (sx d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, sx, hp, hm]
  rfl

theorem axisSegment_sx (d : ℤ) (a b : Pt) :
    axisSegment (sx d a) (sx d b) = (axisSegment a b).map (sx d) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have hx : b1 + d - (a1 + d) = b1 - a1 := by ring
  simp only [axisSegment, sx, hx]
  split_ifs <;> simp_all [List.map_map, Function.comp_def, sx,
    add_assoc, add_comm]

theorem polyline_sx (d : ℤ) : ∀ (L : List Pt), polyline (L.map (sx d)) = (polyline L).map (sx d)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := polyline_sx d (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [polyline, axisSegment_sx, ih, List.map_cons, List.map_append, List.map_drop]

/-- **Serial pieces are translation invariant**: translating the points along
`x` translates the moves and keeps every tile. -/
theorem serialPiece_sx (d : ℤ) (xs : List Pt) (pr : Pt) (inc : String) (edge : ℕ → String)
    (fp : Option (Direction 3 × String)) :
    Tile.Construction.Passes.Lift.Lft1Route.serialPiece (xs.map (sx d)) (sx d pr) inc edge fp =
      (Tile.Construction.Passes.Lift.Lft1Route.serialPiece xs pr inc edge fp).map (tx d) := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Lift.Lft1Route.serialPiece]
  · intro i h1 h2
    simp only [Tile.Construction.Passes.Lift.Lft1Route.serialPiece, List.getElem_map,
      List.getElem_finRange, tx, Tile.Construction.Passes.Lift.Lft1Route.point, Fin.cast_mk]
    refine Prod.ext ?_ ?_
    · simp [sx]
    · funext e
      simp only [Tile.Construction.Passes.Lift.Lft1Route.serialTile,
        Tile.Construction.Passes.Lift.Lft1Route.point,
            Tile.Construction.Passes.Lift.Lft1Route.prior,
        List.getElem_map, List.length_map]
      have hp : ∀ (h : i - 1 < xs.length), (if i = 0 then sx d pr else sx d xs[i - 1]) =
          sx d (if i = 0 then pr else xs[i - 1]) := by intro h; split_ifs <;> rfl
      split_ifs <;> simp_all [toward_sx]

theorem tailPoints_sx (x : ℤ) :
    tailPoints x 0 false = (tailPoints 31 0 false).map (sx (x - 31)) := by
  simp only [tailPoints, ← polyline_sx]
  congr 1
  simp [sx]
  ring

theorem lowerPoints_sx (x : ℤ) (first : Bool) :
    lowerPoints x 0 first = (lowerPoints 31 0 first).map (sx (x - 31)) := by
  simp only [lowerPoints, ← polyline_sx]
  congr 1
  cases first <;> simp [lowerCorners, sx] <;> ring_nf <;> trivial

theorem tailPiece_tx (p : Parity) (k : RouteKey) (x : ℤ) :
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece p k x =
      (Tile.Construction.Passes.Lift.Lft1Route.tailPiece p k 31).map (tx (x - 31)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.tailPiece, tailPoints_sx x, ← serialPiece_sx]
  congr 2
  simp [sx]

theorem lowerPiece_tx (p : Parity) (k : RouteKey) (first : Bool) (x : ℤ) :
    Tile.Construction.Passes.Lift.Lft1Route.lowerPiece p k first x =
      (Tile.Construction.Passes.Lift.Lft1Route.lowerPiece p k first 31).map (tx (x - 31)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.lowerPiece, lowerPoints_sx x, ← serialPiece_sx]
  congr 2
  simp [sx]

theorem segmentPiece_tx (p : Parity) (k : RouteKey) (first : Bool) (j : ℕ) :
    Tile.Construction.Passes.Lift.Lft1Route.segmentPiece p k first j =
      (Tile.Construction.Passes.Lift.Lft1Route.segmentPiece p k first 1).map
        (tx (32 * (j : ℤ) - 32)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.segmentPiece, List.map_append,
      lowerPiece_tx p k first
    (32 * (j : ℤ) - 1), Tile.Construction.Passes.Lift.Lft1Route.westPiece, List.map_map]
  rw [lowerPiece_tx p k first (32 * ((1 : ℕ) : ℤ) - 1), List.map_map]
  congr 1
  · congr 1
    · congr 1; funext m; simp [tx]; ring_nf
    · congr 1; funext i; simp [tx]; ring_nf
  · simp [tx]; ring_nf

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

theorem shear_app {X Y : List SMove} (hX : Low X) (hY : ∀ b B, Y = b :: B → b.1 1 < 13) :
    shearMoves (X ++ Y) = shearMoves X ++ shearMoves Y := by
  cases X with
  | nil => rfl
  | cons a A =>
    cases Y with
    | nil => rw [List.append_nil, show shearMoves ([] : List SMove) = [] from rfl, List.append_nil]
    | cons b B => exact shearMoves_append A B a b (hX.2 a A rfl) (hY b B rfl)

theorem Low_append {X Y : List SMove} (hX : Low X) (hY : Low Y) : Low (X ++ Y) := by
  refine ⟨fun b B h => ?_, fun a A h => ?_⟩
  · cases X with
    | nil => exact hY.1 b B h
    | cons x X' => cases h; exact hX.1 _ _ rfl
  · cases X with
    | nil => exact hY.2 a A h
    | cons x X' =>
      cases Y with
      | nil => simp only [List.append_nil] at h; exact hX.2 a A h
      | cons y Y' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [lastOf_append_cons]
        exact hY.2 y Y' rfl

theorem Low_tx {X : List SMove} (h : Low X) (d : ℤ) : Low (X.map (tx d)) := by
  refine ⟨fun b B hb => ?_, fun a A ha => ?_⟩
  · cases X with
    | nil => cases hb
    | cons x X' =>
      simp only [List.map_cons, List.cons.injEq] at hb
      rw [← hb.1]; simpa [tx] using h.1 x X' rfl
  · cases X with
    | nil => cases ha
    | cons x X' =>
      simp only [List.map_cons, List.cons.injEq] at ha
      rw [← ha.1, ← ha.2, lastOf_map_tx]
      simpa [tx] using h.2 x X' rfl

theorem Low_nil : Low [] := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem shear_flatMap (f : ℕ → List SMove) (hf : ∀ i, Low (f i)) :
    ∀ L : List ℕ, shearMoves (L.flatMap f) = L.flatMap (fun i => shearMoves (f i)) ∧
      Low (L.flatMap f)
  | [] => ⟨rfl, Low_nil⟩
  | i :: L => by
    obtain ⟨h1, h2⟩ := shear_flatMap f hf L
    simp only [List.flatMap_cons]
    exact ⟨by rw [shear_app (hf i) h2.1, h1], Low_append (hf i) h2⟩

theorem pos_self (q : Position 3) : pos (q 0) (q 1) (q 2) = q := by
  funext i; fin_cases i <;> rfl

theorem shearGo_id : ∀ (L : List SMove) (o sp : SMove), o.1 1 < 13 → (∀ m ∈ L, m.1 1 < 13) →
    shearGo o sp L = sp :: L
  | [], _, _, _, _ => rfl
  | cur :: rest, o, sp, ho, hL => by
    have hc := hL cur (by simp)
    have hu : crossesUp o cur = false := by simp [crossesUp]; omega
    have hd : crossesDown o cur = false := by simp [crossesDown]; omega
    have hs : shifted cur = cur := by
      simp only [shifted, if_neg (by omega : ¬ 13 ≤ cur.1 1), add_zero, pos_self]
    simp only [shearGo, hu, hd, hs, Bool.false_eq_true, if_false]
    rw [shearGo_id rest cur cur hc (fun m hm => hL m (by simp [hm]))]

/-- A list below the cut is not sheared. -/
theorem shear_id (X : List SMove) (h : ∀ m ∈ X, m.1 1 < 13) : shearMoves X = X := by
  cases X with
  | nil => rfl
  | cons a A =>
    have ha := h a (by simp)
    have hs : shifted a = a := by
      simp only [shifted, if_neg (by omega : ¬ 13 ≤ a.1 1), add_zero, pos_self]
    simp only [shearMoves, hs]
    exact shearGo_id A a a ha (fun m hm => h m (by simp [hm]))

variable (p : Parity) (k : RouteKey)

theorem segment_one (first : Bool) :
    Tile.Construction.Passes.Lift.Lft1Route.segmentPiece p k first 1 = LoB p k first ++ WB p k := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.segmentPiece, LoB, WB, List.append_assoc]
  norm_num

/-- **The source route, by blocks.** -/
theorem routePieceN_blocks (n : ℕ) (hn : 1 ≤ n) :
    Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n =
      (TB p k).map (tx (32 * (n : ℤ) - 32)) ++
        (List.range n).reverse.flatMap (fun i =>
          (LoB p k (decide (i + 1 = n)) ++ WB p k).map (tx (32 * (i : ℤ)))) ++
        HB p k := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN, TB, HB, List.map_append,
    tailPiece_tx p k (32 * (n : ℤ) - 1)]
  congr 2
  · congr 1
    · congr 1; funext m; simp [tx]; ring_nf
    · simp [tx]; ring_nf
  · congr 1
    funext i
    rw [segmentPiece_tx, segment_one, List.map_append]
    have h : (32 * ((i + 1 : ℕ) : ℤ) - 32) = 32 * (i : ℤ) := by push_cast; ring
    rw [h]

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_tx)

theorem getLast?_lastOf (a : SMove) : ∀ A : List SMove, (a :: A).getLast? = some (lastOf a A)
  | [] => rfl
  | b :: A => by rw [show lastOf a (b :: A) = lastOf b A from rfl, ← getLast?_lastOf b A]; simp

theorem head_of_headLowR (g : LR → String) (X : List MoveR) (h : headLowR X = true) :
    ∀ b B, X.map (relabelMove g) = b :: B → b.1 1 < 13 := by
  intro b B hb
  cases X with
  | nil => simp at hb
  | cons x X' =>
    simp only [List.map_cons, List.cons.injEq] at hb
    rw [← hb.1]
    simpa [relabelMove, headLowR] using h

theorem Low_of_lowR (g : LR → String) (X : List MoveR) (h : lowR X = true) :
    Low (X.map (relabelMove g)) := by
  simp only [lowR, Bool.and_eq_true] at h
  refine ⟨head_of_headLowR g X h.1, fun a A ha => ?_⟩
  have h1 := getLast?_lastOf a A
  rw [← ha, List.getLast?_map] at h1
  cases hx : X.getLast? with
  | none => rw [hx] at h1; simp at h1
  | some x =>
    rw [hx] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [← h1]
    have := h.2
    rw [hx] at this
    simpa [relabelMove] using this

theorem lowR_blocks : lowR (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)]) = true ∧
    lowR (lowerPieceR true 31) = true ∧ lowR (lowerPieceR false 31) = true ∧ lowR WR = true ∧
    headLowR headPieceR = true := by decide

theorem below_WR : ∀ m ∈ WR, m.1 1 < 13 := by
  intro m hm
  have : (WR.all fun m => decide (m.1 1 < 13)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp this) m hm)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3)

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRaw
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)

open Tile.Construction.Passes.Out.BtermLiftJ (P dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx shearMoves_tx)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR spellWR baseR spellR txR TR LoR WR HR routeR tailPieceR tailForkTileR lowerPieceR westPieceR westTileR middleForkTileR headPieceR serialPiece_eq tailPiece_eq headPiece_eq tailForkTile_eq TB LoB WB HB routePieceN_blocks lowR_blocks Low_of_lowR head_of_headLowR below_WR shear_flatMap shear_app shear_id Low_tx Low_append Low shearMoves_relabelR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- Spelling commutes with the `x`-shift. -/
theorem tx_relabel (g : LR → String) (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map (relabelMove g) = (X.map (relabelMove g)).map (tx d) := by
  simp only [List.map_map]
  rfl

/-- The spelled raw route, block by block. -/
theorem rawR_map (g : LR → String) (n : ℕ) :
    (rawR n).map (relabelMove g) =
      (TBr.map (relabelMove g)).map (tx (32 * (n : ℤ) - 32)) ++
        (List.range n).reverse.flatMap (fun i =>
          ((LoBr (decide (i + 1 = n))).map (relabelMove g) ++ WR.map (relabelMove g)).map
            (tx (32 * (i : ℤ)))) ++
        headPieceR.map (relabelMove g) := by
  simp only [rawR, List.map_append, List.map_flatMap, tx_relabel]

theorem TB_eq (p : Parity) (k : RouteKey) : TB p k = TBr.map (relabelMove (spellR p k)) := by
  simp [TB, TBr, tailPiece_eq, tailForkTile_eq, relabelMove]

theorem LoB_eq (p : Parity) (k : RouteKey) (f : Bool) :
    LoB p k f = (LoBr f).map (relabelMove (spellR p k)) := by
  simp only [LoB, LoBr, Tile.Construction.Passes.Lift.Lft1Route.lowerPiece,
      lowerPieceR, ← serialPiece_eq]
  rfl

theorem WB_eq (p : Parity) (k : RouteKey) : WB p k = WR.map (relabelMove (spellR p k)) := by
  simp only [WB, WR, List.map_append, Tile.Construction.Passes.Lift.Lft1Route.westPiece, westPieceR,
      List.map_map]
  congr 1
  · congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [Tile.Construction.Passes.Lift.Lft1Route.westTile, westTileR, relabel]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [Tile.Construction.Passes.Lift.Lft1Route.middleForkTile, middleForkTileR, relabel]
    split_ifs <;> rfl

/-- **The source LIFT_1 route is the raw route spelled by `spellR p k`.** -/
theorem routePieceN_raw (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) :
    routePieceN p k n = (rawR n).map (relabelMove (spellR p k)) := by
  rw [routePieceN_blocks p k n hn, rawR_map, TB_eq, WB_eq,
    show HB p k = headPieceR.map (relabelMove (spellR p k)) from headPiece_eq p k]
  simp only [LoB_eq]

/-- The sheared tail block, at any shift. -/
theorem shear_TB (base : LR → String) (d : ℤ) :
    shearMoves ((TBr.map (relabelMove (spellWR base))).map (tx d)) =
      (TR.map (txR d)).map (relabelMove (spellWR base)) := by
  rw [shearMoves_tx, shearMoves_relabelR base, tx_relabel]
  rfl

/-- The sheared segment (lower path, west chain, middle fork), at any shift. -/
theorem shear_seg (base : LR → String) (f : Bool) (d : ℤ) :
    shearMoves (((LoBr f).map (relabelMove (spellWR base))).map (tx d) ++
        (WR.map (relabelMove (spellWR base))).map (tx d)) =
      ((LoR f).map (txR d)).map (relabelMove (spellWR base)) ++
        (WR.map (txR d)).map (relabelMove (spellWR base)) := by
  obtain ⟨-, l2, l3, l4, -⟩ := lowR_blocks
  have LLo : Low ((LoBr f).map (relabelMove (spellWR base))) := by
    cases f
    · exact Low_of_lowR _ _ l3
    · exact Low_of_lowR _ _ l2
  have LW : Low (WR.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l4
  have hWlow : ∀ m ∈ WR.map (relabelMove (spellWR base)), m.1 1 < 13 := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact below_WR x hx
  rw [← List.map_append, shearMoves_tx, shear_app LLo LW.1, shear_id _ hWlow,
    shearMoves_relabelR base, tx_relabel, tx_relabel, List.map_append]
  rfl

/-- The sheared head. -/
theorem shear_head (base : LR → String) :
    shearMoves (headPieceR.map (relabelMove (spellWR base))) =
      HR.map (relabelMove (spellWR base)) := by
  rw [shearMoves_relabelR base]
  rfl

/-- **The shear of the spelled raw route is the spelled sheared route**, for any
base spelling (`Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq` with the spelling
abstracted). -/
theorem shear_rawR (base : LR → String) (n : ℕ) :
    shearMoves ((rawR n).map (relabelMove (spellWR base))) =
      (routeR n).map (relabelMove (spellWR base)) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowR_blocks
  have LT : Low (TBr.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l1
  have LLo : ∀ f, Low ((LoBr f).map (relabelMove (spellWR base))) := by
    intro f
    cases f
    · exact Low_of_lowR _ _ l3
    · exact Low_of_lowR _ _ l2
  have LW : Low (WR.map (relabelMove (spellWR base))) := Low_of_lowR _ _ l4
  have LH : ∀ b B, headPieceR.map (relabelMove (spellWR base)) = b :: B → b.1 1 < 13 :=
    head_of_headLowR _ _ l5
  have hseg := shear_flatMap (fun i =>
      ((LoBr (decide (i + 1 = n))).map (relabelMove (spellWR base)) ++
        WR.map (relabelMove (spellWR base))).map (tx (32 * (i : ℤ))))
    (fun i => Low_tx (Low_append (LLo _) LW) _) (List.range n).reverse
  rw [rawR_map, shear_app (Low_append (Low_tx LT _) hseg.2) LH, shear_app (Low_tx LT _) hseg.2.1,
    hseg.1, shear_TB, shear_head]
  simp only [routeR, List.map_append, List.map_flatMap, shear_seg]

/-- **The five raw blocks are clean** (no shear or missing label), kernel-checked. -/
theorem clean_blocks :
    TBr.all (fun m => cleanTile m.2) = true ∧ (LoBr true).all (fun m => cleanTile m.2) = true ∧
    (LoBr false).all (fun m => cleanTile m.2) = true ∧ WR.all (fun m => cleanTile m.2) = true ∧
    headPieceR.all (fun m => cleanTile m.2) = true := by
  decide

/-- **The launch label occurs only on the head's last tile, on `+z`**, kernel-checked. -/
theorem launch_blocks :
    TBr.all (fun m => noLaunch m.2) = true ∧ (LoBr true).all (fun m => noLaunch m.2) = true ∧
    (LoBr false).all (fun m => noLaunch m.2) = true ∧ WR.all (fun m => noLaunch m.2) = true ∧
    headPieceR.dropLast.all (fun m => noLaunch m.2) = true ∧
    headPieceR.getLast?.all (fun m => launchZp m.2) = true := by
  decide

theorem headPieceR_ne : headPieceR ≠ [] := by
  intro h
  have : headPieceR.length = 0 := by rw [h]; rfl
  exact absurd this (by decide)

/-- The spelling of a clean label is its base spelling. -/
theorem spellWR_clean (base : LR → String) (l : LR) (hl : cleanL l = true) :
    spellWR base l = base l := by
  cases l <;> first | rfl | (simp [cleanL] at hl)

theorem rawR_split (n : ℕ) :
    rawR n = rawInit n ++ [headPieceR.getLast headPieceR_ne] := by
  simp only [rawR, rawInit, List.append_assoc, List.dropLast_append_getLast]

/-- Every tile of `rawInit n` is a tile of one of the fixed blocks. -/
theorem mem_rawInit (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) :
    ∃ x ∈ TBr ++ LoBr true ++ LoBr false ++ WR ++ headPieceR.dropLast, x.2 = m.2 := by
  simp only [rawInit, List.mem_append, List.mem_flatMap, List.mem_map] at hm
  rcases hm with (⟨x, hx, rfl⟩ | ⟨i, -, x, hx, rfl⟩) | hx
  · exact ⟨x, by simp [hx], rfl⟩
  · rcases hx with hx | hx
    · cases h : decide (i + 1 = n)
      · rw [h] at hx; exact ⟨x, by simp [hx], rfl⟩
      · rw [h] at hx; exact ⟨x, by simp [hx], rfl⟩
    · exact ⟨x, by simp [hx], rfl⟩
  · exact ⟨m, by simp [hx], rfl⟩

theorem rawInit_clean (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) : cleanTile m.2 = true := by
  obtain ⟨x, hx, hxm⟩ := mem_rawInit n m hm
  rw [← hxm]
  obtain ⟨c1, c2, c3, c4, c5⟩ := clean_blocks
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact List.all_eq_true.mp c1 x hx
  · exact List.all_eq_true.mp c2 x hx
  · exact List.all_eq_true.mp c3 x hx
  · exact List.all_eq_true.mp c4 x hx
  · exact List.all_eq_true.mp c5 x (List.mem_of_mem_dropLast hx)

theorem rawInit_noLaunch (n : ℕ) (m : MoveR) (hm : m ∈ rawInit n) : noLaunch m.2 = true := by
  obtain ⟨x, hx, hxm⟩ := mem_rawInit n m hm
  rw [← hxm]
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := launch_blocks
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact List.all_eq_true.mp c1 x hx
  · exact List.all_eq_true.mp c2 x hx
  · exact List.all_eq_true.mp c3 x hx
  · exact List.all_eq_true.mp c4 x hx
  · exact List.all_eq_true.mp c5 x hx

theorem last_clean : cleanTile (headPieceR.getLast headPieceR_ne).2 = true :=
  List.all_eq_true.mp clean_blocks.2.2.2.2 _ (List.getLast_mem headPieceR_ne)

theorem last_launchZp : launchZp (headPieceR.getLast headPieceR_ne).2 = true := by
  have h := launch_blocks.2.2.2.2.2
  rw [List.getLast?_eq_some_getLast headPieceR_ne, Option.all_some] at h
  exact h

/-- **Spellings agreeing off `.launch` give the same raw tiles**, except for the
head's last tile, which carries the launch on `+z`. -/
theorem relabel_rawInit (n : ℕ) {g g' : LR → String}
    (hgg' : ∀ l, cleanL l = true → l ≠ .launch → g l = g' l) (m : MoveR) (hm : m ∈ rawInit n) :
    relabel g m.2 = relabel g' m.2 := by
  have hc := rawInit_clean n m hm
  have hl := rawInit_noLaunch n m hm
  funext e
  have hce := List.all_eq_true.mp hc e (mem_dirs e)
  have hle := List.all_eq_true.mp hl e (mem_dirs e)
  simp only [relabel]
  have hle' := of_decide_eq_true hle
  cases h : m.2 e with
  | none => rfl
  | some l =>
      rw [h] at hce hle'
      simp only [Option.all_some] at hce
      have hl' : l ≠ .launch := fun hl' => hle' (by rw [hl'])
      simp [hgg' l hce hl']

/-- The head's last tile, relabelled with its `+z` face overridden, is the tile
relabelled by the spelling sending `.launch` to the override. -/
theorem relabel_last {g g' : LR → String} (launch : String)
    (hgg' : ∀ l, cleanL l = true → l ≠ .launch → g l = g' l) (hlaunch : g' .launch = launch) :
    setFace (relabel g (headPieceR.getLast headPieceR_ne).2) zp (some launch) =
      relabel g' (headPieceR.getLast headPieceR_ne).2 := by
  have hc := last_clean
  have hz := last_launchZp
  funext e
  have hce := List.all_eq_true.mp hc e (mem_dirs e)
  have hze := List.all_eq_true.mp hz e (mem_dirs e)
  have hze' := of_decide_eq_true hze
  simp only [setFace, relabel]
  by_cases he : e = zp
  · subst he
    rw [if_pos rfl, hze'.mpr rfl, Option.map_some, hlaunch]
  · rw [if_neg he]
    have hnl : (headPieceR.getLast headPieceR_ne).2 e ≠ some .launch :=
      fun h' => he (hze'.mp h')
    cases h : (headPieceR.getLast headPieceR_ne).2 e with
    | none => rfl
    | some l =>
        rw [h] at hce hnl
        simp only [Option.all_some] at hce
        have hl' : l ≠ .launch := fun hl' => hnl (by rw [hl'])
        simp [hgg' l hce hl']

/-- `setLastLaunch` overrides exactly the last move's `+z` face. -/
theorem setLastLaunch_append (m : SMove) (launch : String) :
    ∀ (A : List SMove), Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch (A ++ [m]) launch =
      A ++ [(m.1, setFace m.2 zp (some launch))]
  | [] => rfl
  | [a] => rfl
  | a :: a' :: A => by
      rw [show (a :: a' :: A) ++ [m] = a :: ((a' :: A) ++ [m]) from rfl,
        show Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch (a :: ((a' :: A) ++ [m]))
            launch =
          a :: Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch ((a' :: A) ++ [m]) launch from
              rfl,
        setLastLaunch_append m launch (a' :: A)]
      rfl

end

end Tile.Construction.Passes.Lift.PaintLiftRaw



end

-- source: Tile.Construction.Passes.Lift.PaintLiftCopy
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftCopy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step copySpell copyTile copyStationPiece orderedPass setLastLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx shearMoves_tx lastOf stationPiece_ends)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low shear_app Low_append Low_nil)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftRaw

open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU)

noncomputable section

theorem shiftAt_eq_tx (i : ℕ) (m : SMove) : shiftAt i m = tx (32 * (i : ℤ)) m := rfl

theorem orderedPass_eq (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) :
    orderedPass p j mu bits =
      copyStationsRaw p j mu 0 bits ++
        setLastLaunch ((routePieceN p .D bits.length).map (fun m => (m.1, copyTile j mu m.2)))
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  simp only [orderedPass, copyStationsRaw, shiftAt]
  rfl

theorem lastOf_map (φ : SMove → SMove) : ∀ (a : SMove) (A : List SMove),
    lastOf (φ a) (A.map φ) = φ (lastOf a A)
  | _, [] => rfl
  | _, b :: A => lastOf_map φ b A

/-- A copy station at any offset is low (its first and last cells are at `y = 1`). -/
theorem copyStation_low (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (i : ℕ) :
    Low ((copyStationPiece p j mu b).map (shiftAt i)) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p identityState b
  have hc : (copyStationPiece p j mu b).map (shiftAt i) =
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p identityState b).map
        (fun m => shiftAt i (m.1, copyTile j mu m.2)) := by
    simp only [copyStationPiece, List.map_map]
    rfl
  rw [hc, h, List.map_cons]
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · cases hb
    simp only [shiftAt, pos]
    simp
    omega
  · cases ha'
    rw [show lastOf (shiftAt i (a.1, copyTile j mu a.2))
        (A.map fun m => shiftAt i (m.1, copyTile j mu m.2)) =
        shiftAt i ((lastOf a A).1, copyTile j mu (lastOf a A).2) from
      lastOf_map (fun m => shiftAt i (m.1, copyTile j mu m.2)) a A]
    simp only [shiftAt, pos]
    simp
    omega

theorem copyStationsRaw_low (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ), Low (copyStationsRaw p j mu i bits)
  | [], _ => Low_nil
  | b :: w, i => by
      rw [copyStationsRaw, List.zipIdx_cons, List.flatMap_cons]
      exact Low_append (copyStation_low p j mu b i) (copyStationsRaw_low p j mu w (i + 1))

/-- **The shear of the copy station list is the sheared station list.** -/
theorem shear_copyStations (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ),
      shearMoves (copyStationsRaw p j mu i bits) = copyStationsAt p j mu i bits
  | [], _ => rfl
  | [b], i => by
      simp only [copyStationsRaw, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, copyStationsAt]
      rw [List.map_congr_left (fun m _ => shiftAt_eq_tx i m), shearMoves_tx]
      rfl
  | b :: b' :: w, i => by
      rw [copyStationsRaw, List.zipIdx_cons, List.flatMap_cons,
        shear_app (copyStation_low p j mu b i), List.map_congr_left (fun m _ => shiftAt_eq_tx i m),
        shearMoves_tx]
      · rw [← copyStationsRaw, shear_copyStations p j mu (b' :: w) (i + 1)]
        rfl
      · intro c C hc
        rw [show ((b' :: w).zipIdx (i + 1)).flatMap
            (fun x => (copyStationPiece p j mu x.1).map (shiftAt x.2)) =
            (copyStationPiece p j mu b').map (shiftAt (i + 1)) ++
              copyStationsRaw p j mu (i + 1 + 1) w from by
          rw [List.zipIdx_cons, List.flatMap_cons]; rfl] at hc
        obtain ⟨a, A, h, ha, -⟩ := stationPiece_ends p identityState b'
        have hc' : (copyStationPiece p j mu b').map (shiftAt (i + 1)) =
            (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p identityState b').map
              (fun m => shiftAt (i + 1) (m.1, copyTile j mu m.2)) := by
          simp only [copyStationPiece, List.map_map]
          rfl
        rw [hc', h, List.map_cons, List.cons_append] at hc
        cases hc
        simp only [shiftAt, pos]
        simp
        omega

theorem copyBase_ne (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : l ≠ .launch) :
    copyBase p j mu l = copySpell j mu (baseR p .D l) := by
  cases l <;> first | rfl | exact absurd rfl hl

/-- The two spellings of the copy route agree on clean non-launch labels. -/
theorem copy_spell_agree (p : Parity) (j : Pass) (mu : Mode) (l : LR) (hl : cleanL l = true)
    (hne : l ≠ .launch) :
    (copySpell j mu ∘ spellR p .D) l = spellWR (copyBase p j mu) l := by
  simp only [Function.comp, spellR, spellWR_clean _ _ hl, copyBase_ne p j mu l hne]

/-- **The copy route is the raw route spelled by `copyBase`.** -/
theorem copyRoute_eq (p : Parity) (j : Pass) (mu : Mode) (n : ℕ) (hn : 1 ≤ n) :
    setLastLaunch ((routePieceN p .D n).map (fun m => (m.1, copyTile j mu m.2)))
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) =
      (rawR n).map (relabelMove (spellWR (copyBase p j mu))) := by
  have h1 : (routePieceN p .D n).map (fun m => (m.1, copyTile j mu m.2)) =
      (rawR n).map (relabelMove (copySpell j mu ∘ spellR p .D)) := by
    rw [routePieceN_raw p .D n hn, List.map_map]
    apply List.map_congr_left
    intro m _
    simp only [Function.comp, relabelMove]
    congr 1
    funext d
    simp [copyTile, relabel, Option.map_map]
  rw [h1, rawR_split, List.map_append, List.map_singleton, setLastLaunch_append,
    List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro m hm
    simp only [relabelMove, Prod.mk.injEq, true_and]
    exact relabel_rawInit n (fun l hl hne => copy_spell_agree p j mu l hl hne) m hm
  · simp only [relabelMove, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact relabel_last _ (fun l hl hne => copy_spell_agree p j mu l hl hne) rfl

/-- **The source copy pass is the sheared copy stations, then the spelled
sheared route.** -/
theorem copy_pass_eq_proof (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits =
      copyStationsAt p j mu 0 bits ++
        (routeR bits.length).map (relabelMove (spellWR (copyBase p j mu))) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  rw [Tile.Construction.Passes.Lift.CopyFamily.shearedPass, orderedPass_eq,
      copyRoute_eq p j mu _ hn,
    shear_app (copyStationsRaw_low p j mu bits 0), shear_copyStations, shear_rawR]
  intro c C hc
  have hr := rawR_split bits.length
  have hT : ∃ a A, TBr = a :: A ∧ a.1 1 = 2 := ⟨_, _, rfl, by decide⟩
  obtain ⟨a, A, hTB, ha⟩ := hT
  rw [rawR_map, hTB, List.map_cons, List.map_cons, List.cons_append, List.cons_append] at hc
  cases hc
  simp [tx, relabelMove, ha]

section Lift3Launch

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell northPortSpell)

end Lift3Launch

end

end Tile.Construction.Passes.Lift.PaintLiftCopy



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.PaintLiftCopy in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control (State step written initial) in
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey setFace) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart) in
open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_step copySpell copyTile copyStationPiece orderedPass setLastLaunch) in
open Tile.Construction.Passes.Out.BtermLiftJ (P) in
open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellG2 tag relabel relabelMove ents exitCell exitTile t0Tile routeG readerTileL liftDriver tx lastOf) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellWR baseR spellR luTileR eT headE mvS sh32 routeR TR txR Low) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Construction.Passes.Lift.PaintLiftRaw in
open Tile.Construction.Passes.Lift.PaintLiftPass (copyLU) in
theorem solution :
    ∀ (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []),
    Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits =
      copyStationsAt p j mu 0 bits ++
        (routeR bits.length).map (relabelMove (spellWR (copyBase p j mu))) :=
  @Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq_proof
end
