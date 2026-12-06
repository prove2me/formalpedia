-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections.ordinal_edge
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:14:46.940861+00:00
-- url     : https://prove2.me/submissions/bfd1f02c-8b74-4e05-88af-4d80faace319

import Definitions.hex_b9.hex_34.Def_Tile_Construction_Prefix_EvenDoubleReturnReceivers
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.EvenStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem double_source_size (s : State) (b : Bool) : (doublePiece s b).length = 28 := by
  simp [doublePiece]

end Tile.Construction.Prefix.EvenStation



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem spellMoves_nil : spellMoves [] = [] := rfl

theorem spellMoves_length (l : List (Position 3 × PhysicalTile 3 Label)) :
    (spellMoves l).length = l.length := List.length_map ..

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem outDir_eq {s : State} {b : Bool} {k : ℕ} {d : Direction 3}
    (h : nbr (cell s b k).1 d = (cell s b (k + 1)).1) : outDir s b k = d := by
  unfold outDir
  rw [dif_pos ⟨d, h⟩]
  exact nbr_dir_inj ((Classical.choose_spec (⟨d, h⟩ : ∃ d, nbr (cell s b k).1 d =
    (cell s b (k + 1)).1)).trans h.symm)

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Prefix.EvenStoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.Guide (guideTile guidePiece)

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile detourPiece backwriteIn backwriteResume backwriteEdge)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem store_start_index (s : State) (b : Bool) :
    segStart s b .store = 8 := by
  simp [segStart, before, seg, spellMoves, readerRoles]

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.EvenStoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem source_bounds (b w : Bool) :
    12 ≤ northRunCount b w ∧
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w ∧
    sourceStartY b < sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

theorem roles_length (s : State) (b : Bool) : (roles s b).length = count s b+9 := by
  simp [roles] <;> omega

theorem ordinal_bound (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    ordinal s b r < count s b+9 := by
  cases r <;> simp only [ordinal,Valid] at * <;> omega

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem northShift_pos (y x a z : Int) :
    northShift y (pos x a z) = pos x (a + if y≤a then 1 else 0) z := rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem native_away (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ storeSite s b) : nativeStoreTile false s b q t = wrapNative s t := by
  funext e
  simp [nativeStoreTile,hq]

theorem native_flatMap (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) =
      (rawStorePiece false s b).flatMap (liftRaw s b) := by
  have generic {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,ih]
  rw [shiftedStorePiece,generic]
  apply congrArg (fun f => (rawStorePiece false s b).flatMap f)
  funext a
  rcases a with ⟨q,t⟩
  simp only [liftRaw,storeX,Bool.false_eq_true,if_false,height]
  by_cases hq : q=pos 0 (sourceStoreY (step s b).1) 2 <;>
    simp only [hq,if_true,if_false,List.map_cons,List.map_nil]

theorem lift_front (s : State) (b : Bool) :
    (Tile.Construction.Prefix.EvenStoreStart.rawFront s b).flatMap (liftRaw s b) =
      [move s b .start,move s b .up,move s b .corner] := by
  have h := source_bounds b (step s b).1
  have low : ¬ height s b ≤ sourceStartY b := by dsimp [height]; omega
  have ne : sourceStartY b ≠ height s b := by dsimp [height]; omega
  have ne' : sourceStartY b ≠ height s b-1 := by dsimp [height]; omega
  have patched (z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos 0 (sourceStartY b) z) t = t := by
    funext e
    simp [shiftedStoreTile,storeX,pos_eq_iff,ne,ne']
  have native (z : Int) (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b) z) t = wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  simp only [Tile.Construction.Prefix.EvenStoreStart.rawFront,List.flatMap_cons,List.flatMap_nil,
    liftRaw,northShift_pos,if_neg low,add_zero,patched,native,
    show ¬pos 0 (sourceStartY b) 0=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 1=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 2=pos 0 (height s b) 2 by simp [pos_eq_iff,ne],
    if_false,List.singleton_append,List.cons_append,List.nil_append]
  simp only [startTile,Bool.false_eq_true,if_false,bridgeStartTile,northCornerTile,
    wrap_pair,move,position,tile,input,output,inputPort,query]

theorem lift_run (s : State) (b : Bool) (j : Fin (count s b)) :
    liftRaw s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j) =
      [move s b (.run j.val)] := by
  have h := source_bounds b (step s b).1
  have low : sourceStartY b+1+(j.val:Int) < height s b := by
    have hj := j.isLt
    dsimp [height,count] at *
    omega
  have below : sourceStartY b+1+(j.val:Int)=height s b-1 ↔ j.val+1=count s b := by
    dsimp [height,count] at *
    omega
  have shift : northShift (height s b) (pos 0 (sourceStartY b+1+(j.val:Int)) 2) =
      pos 0 (sourceStartY b+1+(j.val:Int)) 2 := by
    simp [northShift_pos,not_le_of_gt low]
  have native (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2) t =
        wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  have shiftTile :
      shiftedStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2)
        (northRunTile false s b j) =
      tile2 ym (.north (.northPath (trans s b) j.val)) yp
        (if j.val+1<count s b then .north (.northPath (trans s b) (j.val+1))
          else .north (.bridge (trans s b) 0 false)) := by
    funext e
    by_cases hj : j.val+1<count s b
    · have hn : j.val+1≠count s b := by omega
      simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,hn,
        northRunTile,tile2,hj]
    · have heq : j.val+1=count s b := by have := j.isLt; omega
      by_cases he : e=yp
      · subst e
        simp [shiftedStoreTile,storeX,pos_eq_iff,below,heq,tile2,hj,yp,ym]
      · simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,he,
          northRunTile,tile2,hj]
  simp only [liftRaw,shift,shiftTile,native,
    show ¬pos 0 (sourceStartY b+1+(j.val:Int)) 2=pos 0 (height s b) 2 by
      simp [pos_eq_iff,ne_of_lt low],if_false]
  rw [wrap_pair]
  by_cases hj : j.val+1<count s b <;>
    simp [move,position,tile,input,output,inputPort,query,hj]

theorem lift_terminal (s : State) (b : Bool) :
    (evenTerminal false s b).flatMap (liftRaw s b) =
      [move s b .bridge,move s b .turn,move s b .jog,
       move s b .dropTop,move s b .drop,move s b .last] := by
  have shift (x z : Int) : northShift (height s b) (pos x (height s b) z) =
      pos x (height s b+1) z := by simp [northShift_pos]
  have away (x z : Int) (t : PhysicalTile 3 Label)
      (h : ¬(x=2 ∧ z=0)) :
      nativeStoreTile false s b (pos x (height s b+1) z) t=wrapNative s t := by
    apply native_away
    simpa [storeSite,pos_eq_iff] using h
  have bridgeNative : nativeStoreTile false s b (storeBridge false s b).1
      (storeBridge false s b).2=wrapNative s (storeBridge false s b).2 := by
    apply native_away
    simp [storeBridge,storeSite,storeX,pos_eq_iff]
  have shiftTile (x z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos x (height s b) z) t =
        fun e => if x=0 ∧ z=2 ∧ e=ym then
          some (.north (.bridge (trans s b) 0 true)) else t e := by
    funext e
    have hy : height s b≠height s b-1 := by omega
    simp [shiftedStoreTile,storeX,pos_eq_iff,hy,and_assoc,trans]
  have lastNative :
      nativeStoreTile false s b (pos 2 (height s b+1) 0)
        (tile2 zp (.north (.evenDrop (trans s b) 1)) xp
          (.north (.returnPath (trans s b) 0))) = tile s b .last := by
    funext e
    cases ht : hasTail s <;> by_cases hz : e=zp <;> by_cases hx : e=xp <;>
      by_cases hm : e=zm <;>
      simp_all [nativeStoreTile,storeSite,wrapNative,wrapped,tile,tile2,
        input,output,inputPort,query,ht,xp,zp,zm]
  simp only [evenTerminal,List.flatMap_cons,List.flatMap_nil,liftRaw,shift,
    shiftTile,storeX,bridgeNative]
  simp only [pos_eq_iff]
  simp only [show (0:Int)≠2 by decide,show (1:Int)≠0 by decide,
    show (1:Int)≠2 by decide,show (2:Int)≠0 by decide,
    and_self,true_and,and_true,false_and,and_false,if_true,if_false,
    List.cons_append,List.nil_append]
  have no00 : ¬((0:Int)=2 ∧ (2:Int)=0) := by decide
  have no12 : ¬((1:Int)=2 ∧ (2:Int)=0) := by decide
  have no22 : ¬((2:Int)=2 ∧ (2:Int)=0) := by decide
  have no21 : ¬((2:Int)=2 ∧ (1:Int)=0) := by decide
  have away02 := fun t => away 0 2 t no00
  have away12 := fun t => away 1 2 t no12
  have away22 := fun t => away 2 2 t no22
  have away21 := fun t => away 2 1 t no21
  simp only [away02,away12,away22,away21]
  have first : (fun e => if e=ym then some (.north (.bridge (trans s b) 0 true))
      else tile2 ym (.north (.northPath (trans s b) (count s b))) xp
        (.north (.evenJog (trans s b) 0)) e) =
      tile2 ym (.north (.bridge (trans s b) 0 true)) xp
        (.north (.evenJog (trans s b) 0)) := by
    funext e; simp only [tile2]; split_ifs <;> rfl
  rw [first,lastNative]
  simp [storeBridge,wrap_pair,move,position,tile,input,output,inputPort,query,storeX]

theorem store_source (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) = (roles s b).map (move s b) := by
  rw [native_flatMap,Tile.Construction.Prefix.EvenStoreStart.rawStore_eq]
  simp only [List.flatMap_append,lift_front,lift_terminal]
  have run : (Tile.Construction.Prefix.EvenStoreStart.rawRun s b).flatMap (liftRaw s b) =
      (List.finRange (count s b)).map (fun j => move s b (.run j.val)) := by
    change ((List.finRange (count s b)).map _).flatMap _ = _
    rw [List.flatMap_map]
    have hf : (fun j : Fin (count s b) => liftRaw s b
        (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j)) =
        fun j => [move s b (.run j.val)] := by funext j; exact lift_run s b j
    rw [hf]
    have singleton_map {α β : Type} (l : List α) (f : α → β) :
        (l.flatMap fun x => [f x]) = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
    exact singleton_map _ _
  rw [run]
  simp [roles,List.map_append,List.map_map]

theorem store_segment (s : State) (b : Bool) :
    seg s b .store = (roles s b).map (spelledMove s b) := by
  simp only [seg,spellMoves,store_source,List.map_map] <;> rfl

theorem store_length (s : State) (b : Bool) :
    (seg s b .store).length=count s b+9 := by rw [store_segment,List.length_map,roles_length]

theorem roles_index (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    (roles s b)[ordinal s b r]?=some r := by
  have hc := (source_bounds b (step s b).1).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    have hmap : j<((List.finRange (count s b)).map (fun j => StoreRole.run j.val)).length := by
      simpa using hj
    simp only [roles,ordinal,List.append_assoc]
    rw [List.getElem?_append_right (by simp <;> omega)]
    simp only [List.length_cons,List.length_nil]
    rw [show 3+j-3=j by omega,List.getElem?_append_left hmap,
      List.getElem?_eq_getElem hmap]
    simp
  | _ =>
    simp only [roles,ordinal,List.append_assoc,List.getElem?_append,
      List.length_cons,List.length_nil,List.length_map,List.length_finRange] <;>
      (split_ifs <;> first | (exfalso; omega) | (simp_all <;> omega))

theorem cell_role (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r)=spelledMove s b r := by
  have bound : ordinal s b r < (seg s b .store).length := by
    rw [store_length]; exact ordinal_bound s b r hr
  have h := cell_seg s b .store (ordinal s b r) bound
  rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index] at h
  have hh : (seg s b .store)[ordinal s b r]?=some (spelledMove s b r) := by
    rw [store_segment,List.getElem?_map,roles_index s b r hr] <;> rfl
  rw [List.getElem?_eq_getElem bound] at hh
  exact h.trans (Option.some.inj hh)

theorem next_valid (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    Valid s b (nextRole s b r) := by
  cases r with
  | corner =>
    change 0<count s b
    have hc : 12≤count s b := (source_bounds b (step s b).1).1
    omega
  | run j =>
    simp only [nextRole]
    split_ifs with hj
    · exact hj
    · trivial
  | _ => trivial

theorem next_ordinal (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r)
    (hne : r≠.last) : ordinal s b (nextRole s b r)=ordinal s b r+1 := by
  cases r <;> simp only [nextRole,ordinal,Valid] at * <;> try contradiction
  all_goals try omega
  split_ifs <;> simp only [ordinal] <;> omega

theorem doubleFirst_position (s : State) (b : Bool) :
    (doubleFirst s b).1=pos 2 (height s b+1) (-1) := by
  simp [doubleFirst,Tile.Construction.Prefix.EvenStation.doublePoint,
      Tile.Construction.Prefix.EvenStation.doublePoints]

theorem returnFirst_position (s : State) (b : Bool) :
    (returnFirst s b).1=pos 3 (height s b+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnFirst,returnPoint,returnPoints,evenReturnPoints,hw,height,sourceStoreY,
      northShift_pos]

theorem finRange_map_prefix {α : Type} (n : Nat) (hn : 0<n) (f : Fin n → α) :
    ∃ rest, (List.finRange n).map f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩

theorem finRange_flatMap_prefix {α : Type} (n : Nat) (hn : 0<n)
    (f : Fin n → List α) (a : α) (l : List α) (hf : f ⟨0,hn⟩=a::l) :
    ∃ rest, (List.finRange n).flatMap f=a::rest := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := Fin.ext (by simp)
    have hf0 : f (0 : Fin (n+1))=a::l := (congrArg f hz).trans hf
    rw [List.finRange_succ,List.flatMap_cons,hf0]
    exact ⟨_,rfl⟩

theorem double_prefix (s : State) (b : Bool) :
    ∃ rest, Tile.Construction.Prefix.EvenStation.doublePiece s b=doubleFirst s b::rest := by
  let f : Fin 28 → PhysicalMove 3 Label := fun i =>
    let pt := Tile.Construction.Prefix.EvenStation.doublePoint (height s b+1) i
    (pos pt.1 pt.2.1 pt.2.2,Tile.Construction.Prefix.EvenStation.doubleTile s b i)
  have h := finRange_map_prefix 28 (by decide) f
  have hz : (⟨0, by decide⟩ : Fin 28) = 0 := Fin.ext (by simp)
  rw [hz] at h
  simpa only [Tile.Construction.Prefix.EvenStation.doublePiece,doubleFirst,height,f] using h

theorem return_prefix (s : State) (b : Bool) :
    ∃ rest, (shiftedReturnPiece false s b).map (fun (q,t) =>
      (q,nativeReturnTile false s b q t))=returnFirst s b::rest := by
  have firstNotDown : crossesDown false (step s b).1 ⟨0,return_count_pos _⟩=false := by
    cases hw : (step s b).1 <;>
      simp [crossesDown,returnPoint,returnPoints,evenReturnPoints,successor,hw,sourceStoreY]
  have head : ∃ rest, shiftedReturnPiece false s b =
      (let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
       let pt := returnPoint false (step s b).1 i
       (northShift (height s b) (pos pt.1 pt.2.1 pt.2.2),shiftedReturnTile false s b i))::rest := by
    unfold shiftedReturnPiece
    apply finRange_flatMap_prefix _ (return_count_pos _) _ _ []
    simp only [firstNotDown,Bool.false_eq_true,if_false]
  obtain ⟨rest,he⟩ := head
  rw [he,List.map_cons]
  exact ⟨_,rfl⟩

theorem after_store_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .store=spellMove (exitMove s b)::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := double_prefix s b
    simp only [after,seg,exitMove,ht,if_true,spellMoves,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    obtain ⟨rest,he⟩ := return_prefix s b
    simp only [after,seg,exitMove,ht,Bool.false_eq_true,if_false,spellMoves,List.map_nil,
      List.nil_append,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) :
    cell s b (8+(count s b+9))=spellMove (exitMove s b) := by
  obtain ⟨rest,he⟩ := after_store_prefix s b
  unfold cell
  rw [route_split s b .store,he]
  have hbefore : (before s b .store).length=8 :=
    Tile.Construction.Prefix.EvenStoreStart.store_start_index s b
  rw [List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by rw [hbefore]; omega)]
  rw [hbefore,show 8+(count s b+9)-8=count s b+9 by omega,
    List.getElem?_append_right (by rw [store_length])]
  rw [store_length,Nat.sub_self,List.getElem?_cons_zero] <;> rfl

theorem cell_next (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    cell s b (8+ordinal s b r+1)=spellMove (nextMove s b r) := by
  by_cases he : r=.last
  · subst r
    rw [show 8+ordinal s b .last+1=8+(count s b+9) by simp only [ordinal]; omega,cell_exit] <;> rfl
  · have h := cell_role s b (nextRole s b r) (next_valid s b r hr)
    rw [next_ordinal s b r hr he] at h
    simpa only [nextMove,if_neg he,Nat.add_assoc,spelledMove,spellMove,move] using h

theorem role_geometry (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    nbr (position s b r) (output s r)=(nextMove s b r).1 := by
  have hc := source_bounds b (step s b).1
  cases r with
  | run j =>
    have hj : j<count s b := hr
    by_cases hn : j+1<count s b
    · simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
    · have he : sourceStartY b+1+(j:Int)+1=height s b := by dsimp [height,count] at *; omega
      simp only [nextMove,nextRole,hn,if_true,if_false,move,position,output] <;>
        (ext axis; fin_cases axis <;>
          simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  | last =>
    simp only [nextMove,if_pos rfl,exitMove,output,position]
    cases ht : hasTail s <;> simp only [ht,Bool.false_eq_true,if_true,if_false]
    · rw [returnFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,
          AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
    · rw [doubleFirst_position]
      ext axis; fin_cases axis <;> simp [nbr,Position.translate,pos,Direction.step,
          AxisSign.coefficient,
        xp,xm,yp,ym,zp,zm]
  | _ =>
    simp only [nextMove,nextRole,move,position,output] <;>
      (ext axis; fin_cases axis <;>
        simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
            xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

theorem role_outDir (s : State) (b : Bool) (r : StoreRole) (hr : Valid s b r) :
    outDir s b (8+ordinal s b r)=output s r := by
  apply outDir_eq
  rw [cell_role s b r hr,cell_next s b r hr]
  exact role_geometry s b r hr

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenStoreReceivers



end

-- source: Tile.Construction.Prefix.EvenDoubleReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Closed form of the two original fourteen-cell geometric runs. -/
theorem point_eq (y : Int) (i : Fin 28) :
    doublePoint y i = if i.val<14 then (2,y,-(i.val:Int)-1) else (3,y,(i.val:Int)-28) := by
  let low : List Pt := (List.range 14).map (fun k => (2,y,-((k+1:Nat):Int)))
  let high : List Pt := (List.range 14).map (fun k => (3,y,-((14-k:Nat):Int)))
  have hlow : low.length=14 := by simp [low]
  have hhigh : high.length=14 := by simp [high]
  have hb : i.val<(low++high).length := by
    simpa only [List.length_append,hlow,hhigh] using i.isLt
  change (low++high)[i.val]'hb = _
  by_cases hi : i.val<14
  · simp only [hi,if_true]
    rw [List.getElem_append_left (by omega)]
    simp only [low,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · dsimp only
        omega
  · simp only [hi,if_false]
    rw [List.getElem_append_right (by omega)]
    simp only [high,hlow,List.getElem_map,List.getElem_range]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · have hib := i.isLt
        dsimp only
        omega

theorem position_eq (s : State) (b : Bool) (i : Fin 28) :
    position s b i = if i.val<14 then pos 2 (height s b+1) (-(i.val:Int)-1)
      else pos 3 (height s b+1) ((i.val:Int)-28) := by
  unfold position
  rw [point_eq]
  split_ifs <;> rfl

theorem geometry (s : State) (b : Bool) (i : Fin 28) :
    nbr (position s b i) (output i)=(nextMove s b i).1 := by
  have hb := i.isLt
  unfold nextMove
  split_ifs with hn
  · simp only [move,position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)
  · rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst_position]
    simp only [position_eq,output]
    split_ifs <;>
      (ext axis; fin_cases axis <;>
       simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
         xp,xm,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

/-- Exact preservation of original source list and ordering. -/
theorem piece_source (s : State) (b : Bool) :
    doublePiece s b=(List.finRange 28).map (move s b) := rfl

theorem segment_source (s : State) (b : Bool) (ht : hasTail s=true) :
    seg s b .double=(List.finRange 28).map (spelledMove s b) := by
  simp only [seg,ht,if_true,spellMoves,piece_source,List.map_map]
  rfl

theorem segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by rw [segment_source s b ht]; simp

theorem source_spec (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val)=spelledMove s b i := by
  have hb : i.val<(seg s b .double).length := by
    simpa only [segment_length s b ht] using i.isLt
  rw [cell_seg s b .double i.val hb]
  simpa [segment_source s b ht] using
    (rfl : spelledMove s b i=spelledMove s b i)

theorem after_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .double=
      spellMove (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s
          b)::rest := by
  obtain ⟨rest,he⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

theorem cell_exit (s : State) (b : Bool) (ht : hasTail s=true) :
    cell s b (segStart s b .double+28)=
      spellMove (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s b) := by
  obtain ⟨rest,he⟩ := after_prefix s b
  unfold cell
  rw [route_split s b .double,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by unfold segStart; omega)]
  rw [show segStart s b .double+28-(before s b .double).length=28 by
    unfold segStart; omega]
  rw [
    List.getElem?_append_right (by rw [segment_length s b ht]),
    segment_length s b ht,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem cell_next (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    cell s b (segStart s b .double+i.val+1)=spellMove (nextMove s b i) := by
  by_cases hi : i.val+1<28
  · rw [show segStart s b .double+i.val+1=segStart s b .double+(i.val+1) by omega,
      source_spec s b ht ⟨i.val+1,hi⟩]
    simp only [nextMove,hi,↓reduceDIte,spellMove,move,spelledMove]
  · have he : i.val=27 := by have hb := i.isLt; omega
    rw [show segStart s b .double+i.val+1=segStart s b .double+28 by omega,cell_exit s b ht]
    simp only [nextMove,hi,↓reduceDIte]

theorem source_outDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    outDir s b (segStart s b .double+i.val)=output i := by
  apply outDir_eq
  rw [source_spec s b ht i,cell_next s b ht i]
  exact geometry s b i

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem map_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g = xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,ih]

/-- Exact source equality, including the bridge's conditional placement. -/
theorem return_source (s : State) (b : Bool) :
    nativeSource s b = (roles s b).map (roleMove s b) := by
  unfold nativeSource shiftedReturnPiece roles
  rw [map_flatMap,map_flatMap]
  apply congrArg (fun f =>
    (List.finRange (returnPoints false (step s b).1).length).flatMap f)
  funext i
  cases hc : crossesDown false (step s b).1 i <;>
    simp only [roleBlock,hc,Bool.false_eq_true,if_true,if_false,
      List.map_cons,List.map_nil,roleMove,bridgeMove,pathMove,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,height]

theorem return_segment (s : State) (b : Bool) :
    seg s b .ret = (roles s b).map (fun r => spellMove (roleMove s b r)) := by
  change (nativeSource s b).map spellMove = _
  rw [return_source,List.map_map]
  rfl

theorem return_length_roles (s : State) (b : Bool) :
    (seg s b .ret).length = (roles s b).length := by
  rw [return_segment,List.length_map]

/-- Every original RETURN ordinal is identified with its exact source role.
No alternate schedule, postulated receiver, or generated stock is substituted. -/
theorem cell_ordinal (s : State) (b : Bool) (j : Nat)
    (hj : j < (seg s b .ret).length) :
    cell s b (segStart s b .ret+j) =
      spellMove (roleMove s b ((roles s b)[j]'(by
        simpa only [return_length_roles] using hj))) := by
  have hj' : j < (roles s b).length := by
    simpa only [return_length_roles] using hj
  have he : (seg s b .ret)[j]?=
      some (spellMove (roleMove s b ((roles s b)[j]'hj'))) := by
    simp only [return_segment,List.getElem?_map,
      List.getElem?_eq_getElem hj',Option.map_some]
  rw [List.getElem?_eq_getElem hj] at he
  exact (cell_seg s b .ret j hj).trans (Option.some.inj he)

theorem crossed_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) : i.val=if w then 8 else 4 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w-1 ∧
      (predecessor false w i).2.1=sourceStoreY w := by
    simpa only [crossesIn,decide_eq_true_eq] using hc
  exact below_index w i hh.1

theorem returnPoints_suffix (w : Bool) :
    returnPoints false w = stemPoints w ++ [(3,1,0),(4,1,0)] := by
  simp only [returnPoints_sections,stemPoints,lowPoints,List.append_assoc,
    List.cons_append,List.nil_append]

theorem last_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have he : (returnPoints false w)[i.val]?=some ((4 : Int),(1 : Int),(0 : Int)) := by
    rw [hv,returnPoints_suffix,List.getElem?_append_right (by omega)]
    simp only [show (stemPoints w).length+1-(stemPoints w).length=1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at he
  exact Option.some.inj he

theorem low_shift (w : Bool) (x z : Int) :
    northShift (sourceStoreY w) (pos x 1 z)=pos x 1 z := by
  cases w <;> simp [northShift,sourceStoreY,pos]

theorem last_position (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).1=pos 4 1 0 := by
  simp only [pathMove,Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,
    last_point _ i hl,height,low_shift]

theorem last_to_lo_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    nbr (pathMove s b i).1 xp=(loFirst s b).1 := by
  rw [last_position s b i hl]
  change nbr (pos 4 1 0) xp=pos 5 1 0
  decide

/-- The two crossing endpoints are obtained from their already identified
source indices, rather than by an index census. -/
theorem crossing_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    returnPoint false w i=(3,sourceStoreY w,3) := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hn⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hn⟩
    change n=7 at hv
    subst n
    rfl

theorem crossed_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    returnPoint false w i=(3,sourceStoreY w-1,3) := by
  have hv := crossed_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hn⟩
    change n=4 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hn⟩
    change n=8 at hv
    subst n
    rfl

theorem crossesIn_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true)
    (hn : i.val+1<(returnPoints false w).length) :
    crossesIn false w ⟨i.val+1,hn⟩=true := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hi⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hi⟩
    change n=7 at hv
    subst n
    rfl

theorem path_bridge_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    nbr (pathMove s b i).1 ym=(bridgeMove s b).1 := by
  simp only [pathMove,Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,
    crossing_point _ i hc,bridgeMove,returnBridge,Bool.false_eq_true,if_false,height]
  ext axis
  fin_cases axis <;>
    simp [northShift,nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega

theorem bridge_path_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length) :
    nbr (bridgeMove s b).1 ym=(pathMove s b ⟨i.val+1,hn⟩).1 := by
  have hi := crossesIn_next (step s b).1 i hc hn
  simp only [pathMove,Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,
    crossed_point _ _ hi,bridgeMove,returnBridge,Bool.false_eq_true,if_false,height]
  ext axis
  fin_cases axis <;>
    simp [northShift,nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The authentic no-tail branch contributes no DOUBLE occurrence. -/
theorem double_segment_empty (s : State) (b : Bool) (ht : hasTail s=false) :
    seg s b .double=[] := by
  simp only [seg,ht,Bool.false_eq_true,if_false,spellMoves_nil]

/-- The authentic tail branch retains all twenty-eight original DOUBLE cells. -/
theorem double_segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by
  simp only
      [seg,ht,if_true,spellMoves_length,Tile.Construction.Prefix.EvenStation.double_source_size]

/-- Original source concatenation, independently of tail presence. -/
theorem double_start_eq_store_end (s : State) (b : Bool) :
    segStart s b .double=segStart s b .store+(seg s b .store).length := by
  simp only [segStart,before,List.length_append]

/-- Original source concatenation, independently of tail presence. -/
theorem return_start_eq_double_end (s : State) (b : Bool) :
    segStart s b .ret=segStart s b .double+(seg s b .double).length := by
  simp only [segStart,before,List.length_append]

/-- Empty DOUBLE makes RETURN the next original nonempty source segment. -/
theorem return_start_eq_store_end (s : State) (b : Bool) (ht : hasTail s=false) :
    segStart s b .ret=segStart s b .store+(seg s b .store).length := by
  rw [return_start_eq_double_end,double_segment_empty s b ht]
  simp only [List.length_nil,Nat.add_zero,double_start_eq_store_end]

/-- All twenty-eight original DOUBLE occurrences precede the RETURN head. -/
theorem return_start_eq_double_add28 (s : State) (b : Bool) (ht : hasTail s=true) :
    segStart s b .ret=segStart s b .double+28 := by
  rw [return_start_eq_double_end,double_segment_length s b ht]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped pos_eq_iff)

/-- The original shifted/native LO list begins at x=5 with both original labels. -/
theorem native_lo_prefix (s : State) (b : Bool) :
    ∃ rest,(shiftedLoTail false s b).map (fun (q,t) =>
      (q,nativeLoTile false s b q t))=loFirst s b::rest := by
  have firstAway : nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1)))=
      wrapNative s (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) := by
    funext d
    simp [nativeLoTile,pos_eq_iff]
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,low_shift,firstAway,
        Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair]
  exact ⟨_,rfl⟩

/-- The actual route suffix after RETURN starts with the original native LO head. -/
theorem after_return_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .ret=spellMove (loFirst s b)::rest := by
  obtain ⟨rest,he⟩ := native_lo_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

/-- The exact source cell after the full original RETURN segment. -/
theorem cell_after_return (s : State) (b : Bool) :
    cell s b (segStart s b .ret+(seg s b .ret).length)=spellMove (loFirst s b) := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  unfold cell segStart
  rw [route_split s b .ret,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] <;> rfl

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem length_eq (w : Bool) : (returnPoints false w).length=rise w+25 := by
  cases w <;> simp [returnPoints,evenReturnPoints,rise]

theorem prefix_length_eq (w : Bool) : (prefixPoints w).length=rise w+4 := by
  cases w <;> simp [prefixPoints,rise]

/-- Only the short literal corner blocks are split. The seventeen-cell
straight section is handled by its arbitrary source range index. -/
theorem point_eq (w : Bool) (i : Fin (returnPoints false w).length) :
    returnPoint false w i=point w i.val := by
  rcases i with ⟨n,hn⟩
  apply Option.some.inj
  change some ((returnPoints false w)[n]'hn)=some (point w n)
  rw [← List.getElem?_eq_getElem hn,returnPoints_sections_nat,List.append_assoc]
  by_cases hp : n<(prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp]
    apply congrArg some
    cases w with
    | false =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
        simp only [prefix_length_eq,rise,Bool.false_eq_true,if_false] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
    | true =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
        simp only [prefix_length_eq,rise,if_true] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)]
    by_cases hm : n-(prefixPoints w).length<17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length := by
        simpa only [List.length_map,List.length_range] using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm']
      apply congrArg some
      simp only [List.getElem_map,List.getElem_range,prefix_length_eq]
      have hlo : rise w+4≤n := by rw [prefix_length_eq] at hp; omega
      have hhi : n≤rise w+20 := by rw [prefix_length_eq] at hm; omega
      have h0 : ¬n≤rise w := by omega
      have h1 : ¬n≤rise w+3 := by omega
      simp only [point,h0,h1,hhi,if_false,if_true]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp only
          omega
        · rfl
    · have hm' : ((List.range 17).map
          (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length ≤ n-(prefixPoints w).length := by
        simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm']
      simp only [List.length_map,List.length_range,prefix_length_eq]
      have hlo : rise w+21≤n := by rw [prefix_length_eq] at hp hm; omega
      have hhi : n<rise w+25 := by simpa only [length_eq] using hn
      have hc : n=rise w+21 ∨ n=rise w+22 ∨ n=rise w+23 ∨ n=rise w+24 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        cases w <;> simp [lowPoints,point,rise,sourceStoreY]

/-- Raw source successor and predecessor use the very same original indices. -/
theorem predecessor_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    predecessor false w ⟨i.val+1,hn⟩=returnPoint false w i := by
  simp only [predecessor,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false]
  congr 1

/-- The two raw faces on an ordinary edge are genuinely opposite. -/
theorem raw_direction_opposite (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    (toward (returnPoint false w i) (successor false w i)).opposite=
      toward (returnPoint false w ⟨i.val+1,hn⟩)
        (predecessor false w ⟨i.val+1,hn⟩) := by
  rw [predecessor_next w i hn]
  simp only [successor,dif_pos hn,point_eq,Fin.val_mk]
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

/-- Ordinary raw source positions are neighboring lattice cells. -/
theorem raw_geometry (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    let q := returnPoint false w i
    let r := returnPoint false w ⟨i.val+1,hn⟩
    nbr (pos q.1 q.2.1 q.2.2) (toward q r)=pos r.1 r.2.1 r.2.2 := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  simp only [point_eq,Fin.val_mk]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals (ext axis; fin_cases axis <;>
    simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,
      xp,xm,yp,ym,zp,zm,Matrix.vecHead,Matrix.vecTail] <;> omega)

/-- An ordinary edge stays on one side of the source's north-shift threshold. -/
theorem same_shift_band (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) (hc : crossesDown false w i=false) :
    (sourceStoreY w≤(returnPoint false w i).2.1) ↔
      sourceStoreY w≤(returnPoint false w ⟨i.val+1,hn⟩).2.1 := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  have hlo : 1<sourceStoreY w := by cases w <;> simp [sourceStoreY]
  have hnc : ¬((point w i.val).2.1=sourceStoreY w ∧
      (point w (i.val+1)).2.1=sourceStoreY w-1) := by
    intro he
    have ht : crossesDown false w i=true := by
      simpa only [crossesDown,successor,dif_pos hn,point_eq,decide_eq_true_eq] using he
    rw [hc] at ht
    cases ht
  simp only [point_eq,Fin.val_mk]
  unfold point at hnc ⊢
  split_ifs at hnc ⊢ <;> dsimp only at hnc ⊢ <;> omega

/-- Equal north-shift decisions commute with any one-step lattice translation. -/
theorem shift_geometry (y : Int) (p q : Pt) (d : Direction 3)
    (hgeo : nbr (pos p.1 p.2.1 p.2.2) d=pos q.1 q.2.1 q.2.2)
    (hband : (y≤p.2.1) ↔ y≤q.2.1) :
    nbr (northShift y (pos p.1 p.2.1 p.2.2)) d=
      northShift y (pos q.1 q.2.1 q.2.2) := by
  have h0 := congrFun hgeo 0
  have h1 := congrFun hgeo 1
  have h2 := congrFun hgeo 2
  by_cases hp : y≤p.2.1
  · have hq : y≤q.2.1 := hband.mp hp
    ext axis; fin_cases axis <;>
      simp [nbr,Position.translate,northShift,pos,hp,hq] at h0 h1 h2 ⊢ <;> omega
  · have hq : ¬y≤q.2.1 := fun h => hp (hband.mpr h)
    ext axis; fin_cases axis <;>
      simp [nbr,Position.translate,northShift,pos,hp,hq] at h0 h1 h2 ⊢ <;> omega

/-- The actual shifted/native placements are adjacent across every ordinary edge. -/
theorem ordinary_geometry (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    nbr (pathMove s b i).1
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i))=
      (pathMove s b ⟨i.val+1,hn⟩).1 := by
  simp only [pathMove,Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,height,
    successor,dif_pos hn]
  exact shift_geometry _ _ _ _ (raw_geometry _ i hn) (same_shift_band _ i hn hc)

theorem crossing_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (successor false w i)=ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]

theorem raw_first_input (w : Bool) (i : Fin (returnPoints false w).length) (hi : i.val=0) :
    toward (returnPoint false w i) (predecessor false w i)=xm := by
  simp [predecessor,point_eq,point,hi,toward]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem edge_geometry (s : State) (b : Bool) (e : Edge s b) :
    nbr (current s b e).1 (out s b e)=(next s b e).1 := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_geometry s b i hn hc
  | intoBridge i hc => exact path_bridge_geometry s b i hc
  | outOfBridge i hc => exact bridge_path_geometry s b i hc _
  | toLo i hl => exact last_to_lo_geometry s b i hl

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

theorem current_role_move (s : State) (b : Bool) (e : Edge s b) :
    roleMove s b (currentRole s b e)=current s b e := by
  cases e <;> rfl

theorem next_role_move (s : State) (b : Bool) (e : Edge s b)
    (r : ReturnRole s b) (hr : nextRole s b e=some r) :
    roleMove s b r=next s b e := by
  cases e with
  | ordinary i hn hc =>
    have he : ReturnRole.path ⟨i.val+1,hn⟩=r := Option.some.inj hr
    subst r
    rfl
  | intoBridge i hc =>
    have he : ReturnRole.bridge=r := Option.some.inj hr
    subst r
    rfl
  | outOfBridge i hc =>
    have he : ReturnRole.path ⟨i.val+1,crossing_has_next _ i hc⟩=r :=
      Option.some.inj hr
    subst r
    rfl
  | toLo i hl => cases hr

theorem terminal_next_move (s : State) (b : Bool) (e : Edge s b)
    (he : nextRole s b e=none) : next s b e=loFirst s b := by
  cases e with
  | ordinary i hn hc => cases he
  | intoBridge i hc => cases he
  | outOfBridge i hc => cases he
  | toLo i hl => rfl

theorem chainTo_append {α : Type} (R : α → α → Prop) (stop : α)
    (xs ys : List α) : ChainTo R (ys.headD stop) xs →
    ChainTo R stop ys → ChainTo R stop (xs++ys) := by
  induction xs with
  | nil => intro hx hy; exact hy
  | cons a xs ih =>
    intro hx hy
    rcases hx with ⟨hfirst,hrest⟩
    refine ⟨?_,ih hrest hy⟩
    cases xs with
    | nil => exact hfirst
    | cons c cs => exact hfirst

/-- List-recursive index elimination for the finite chain. -/
theorem chainTo_get {α : Type} (R : α → α → Prop) (stop : α)
    (xs : List α) : ChainTo R stop xs →
    ∀ (j : Nat) (hj : j<xs.length),R xs[j] ((xs[j+1]?).getD stop) := by
  induction xs with
  | nil => intro h j hj; simp at hj
  | cons a xs ih =>
    intro h j hj
    rcases h with ⟨hfirst,hrest⟩
    cases j with
    | zero =>
      cases xs with
      | nil => exact hfirst
      | cons c cs => exact hfirst
    | succ j =>
      have hj' : j<xs.length := by
        simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      simpa only [List.getElem_cons_succ,List.getElem?_cons_succ] using
        ih hrest j hj'

theorem map_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g=xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,ih]

/-- The head is inherited from the first nonempty block of the original range. -/
theorem finRange_flatMap_head {α : Type} (n : Nat)
    (f : Fin (n+1) → List α) (a stop : α) (tail : List α)
    (hf : f 0=a::tail) : ((List.finRange (n+1)).flatMap f).headD stop=a := by
  rw [List.finRange_succ,List.flatMap_cons,hf,List.cons_append]
  rfl

/-- Structural composition of consecutive nonempty source blocks.
The induction follows `List.finRange_succ`; no raw-index census is used. -/
theorem chainTo_finRange {α : Type} (R : α → α → Prop) (stop : α) :
    ∀ (n : Nat) (entry : Fin n → α) (f : Fin n → List α),
    (∀ i,∃ tail,f i=entry i::tail) →
    (∀ i,ChainTo R (if hn : i.val+1<n then entry ⟨i.val+1,hn⟩ else stop) (f i)) →
    ChainTo R stop ((List.finRange n).flatMap f) := by
  intro n
  induction n with
  | zero =>
    intro entry f hf hc
    change True
    trivial
  | succ n ih =>
    intro entry f hf hc
    let entry' : Fin n → α := fun i => entry i.succ
    let f' : Fin n → List α := fun i => f i.succ
    have hf' : ∀ i,∃ tail,f' i=entry' i::tail := fun i => hf i.succ
    have hc' : ∀ i,ChainTo R
        (if hn : i.val+1<n then entry' ⟨i.val+1,hn⟩ else stop) (f' i) := by
      intro i
      by_cases hn : i.val+1<n
      · have hn' : i.succ.val+1<n+1 := by
          change i.val+1+1<n+1
          omega
        have he : (⟨i.succ.val+1,hn'⟩ : Fin (n+1))=
            (⟨i.val+1,hn⟩ : Fin n).succ := by
          apply Fin.ext
          rfl
        simpa only [entry',f',dif_pos hn,dif_pos hn',he] using hc i.succ
      · have hn' : ¬i.succ.val+1<n+1 := by
          change ¬i.val+1+1<n+1
          omega
        simpa only [entry',f',dif_neg hn,dif_neg hn'] using hc i.succ
    have htail := ih entry' f' hf' hc'
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change ChainTo R stop (f 0++(List.finRange n).flatMap f')
    apply chainTo_append R stop _ _ ?_ htail
    cases n with
    | zero =>
      change ChainTo R stop (f 0)
      have hn : ¬(0 : Fin 1).val+1<1 := by decide
      simpa only [dif_neg hn] using hc 0
    | succ n =>
      obtain ⟨tail,he⟩ := hf' 0
      have hhead : ((List.finRange (n+1)).flatMap f').headD stop=entry' 0 :=
        finRange_flatMap_head n f' (entry' 0) stop tail he
      rw [hhead]
      have hn : (0 : Fin (n+1+1)).val+1<n+1+1 := by simp
      have he : (⟨(0 : Fin (n+1+1)).val+1,hn⟩ : Fin (n+1+1))=
          (0 : Fin (n+1)).succ := by
        apply Fin.ext
        change (0 : Fin (n+1+1)).val+1=(0 : Fin (n+1)).val+1
        simp only [Fin.val_zero]
      simpa only [dif_pos hn,entry',he] using hc 0

/-- Every source block retains its original path role at the front. -/
theorem roleBlock_prefix (s : State) (b : Bool) (i : PathIndex s b) :
    ∃ tail,roleBlock s b i=ReturnRole.path i::tail := by
  cases hc : crossesDown false (step s b).1 i with
  | false => exact ⟨[],by simp [roleBlock,hc]⟩
  | true => exact ⟨[.bridge],by simp [roleBlock,hc]⟩

/-- The actual original RETURN list starts with raw path index zero. -/
theorem roles_prefix (s : State) (b : Bool) :
    ∃ tail,roles s b=ReturnRole.path
      ⟨0,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩::tail := by
  let i : PathIndex s b :=
    ⟨0,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩
  obtain ⟨tail,he⟩ := roleBlock_prefix s b i
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_flatMap_prefix _
    (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _) (roleBlock s b)
    (ReturnRole.path i) tail he

/-- Authentic source-edge adjacency for the unchanged flattened role list. -/
theorem roles_chain (s : State) (b : Bool) :
    ChainTo (RoleEdge s b) none ((roles s b).map some) := by
  unfold roles
  rw [map_flatMap]
  apply chainTo_finRange (RoleEdge s b) none _ (fun i => some (.path i))
  · intro i
    obtain ⟨tail,he⟩ := roleBlock_prefix s b i
    exact ⟨tail.map some,by rw [he,List.map_cons]⟩
  · intro i
    cases hc : crossesDown false (step s b).1 i with
    | false =>
      simp only [roleBlock,hc,Bool.false_eq_true,if_false,List.map_cons,List.map_nil]
      by_cases hn : i.val+1<(returnPoints false (step s b).1).length
      · rw [dif_pos hn]
        exact ⟨⟨.ordinary i hn hc,rfl,rfl⟩,True.intro⟩
      · rw [dif_neg hn]
        have hl : i.val+1=(returnPoints false (step s b).1).length := by
          have hi := i.isLt
          omega
        exact ⟨⟨.toLo i hl,rfl,rfl⟩,True.intro⟩
    | true =>
      have hn := crossing_has_next (step s b).1 i hc
      simp only [roleBlock,hc,if_true,List.map_cons,List.map_nil,dif_pos hn]
      exact ⟨⟨.intoBridge i hc,rfl,rfl⟩,
        ⟨⟨.outOfBridge i hc,rfl,rfl⟩,True.intro⟩⟩

theorem option_some_getD_none {α : Type} (o : Option α) :
    (o.map some).getD none=o := by cases o <;> rfl

/-- Every original ordinal has its own actual next role, including the sole
LO boundary at the end. Both identities refer to the same authentic edge. -/
theorem ordinal_role_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(roles s b).length) :
    ∃ e : Edge s b,(roles s b)[j]=currentRole s b e ∧
      (roles s b)[j+1]?=nextRole s b e := by
  have hm : j<((roles s b).map some).length := by simpa only [List.length_map] using hj
  have he := chainTo_get (RoleEdge s b) none ((roles s b).map some)
    (roles_chain s b) j hm
  simp only [List.getElem_map,List.getElem?_map,option_some_getD_none] at he
  obtain ⟨e,hcurrent,hnext⟩ := he
  exact ⟨e,Option.some.inj hcurrent,hnext⟩

theorem index_past_end {α : Type} (xs : List α) :
    ∀ (j : Nat),xs.length≤j → xs[j]?=none := by
  induction xs with
  | nil => intro j hj; cases j <;> rfl
  | cons a xs ih =>
    intro j hj
    cases j with
    | zero => simp only [List.length_cons] at hj; omega
    | succ j =>
      have hj' : xs.length≤j := by simp only [List.length_cons] at hj; omega
      simpa only [List.getElem?_cons_succ] using ih j hj'

/-- Convert both exact role identities for one edge to both actual route
cells. The final ordinal uses the already derived original native LO head. -/
theorem cells_of_roles (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) (e : Edge s b)
    (hcurrent : (roles s b)[j]'(by simpa only [return_length_roles] using hj)=
      currentRole s b e)
    (hnext : (roles s b)[j+1]?=nextRole s b e) :
    cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
    cell s b (segStart s b .ret+j+1)=spellMove (next s b e) := by
  constructor
  · rw [cell_ordinal s b j hj,hcurrent,current_role_move]
  · by_cases hn : j+1<(seg s b .ret).length
    · have hn' : j+1<(roles s b).length := by
        simpa only [return_length_roles] using hn
      have he : nextRole s b e=some ((roles s b)[j+1]) :=
        hnext.symm.trans (List.getElem?_eq_getElem hn')
      rw [show segStart s b .ret+j+1=segStart s b .ret+(j+1) by omega,
        cell_ordinal s b (j+1) hn,next_role_move s b e _ he]
    · have hl : j+1=(seg s b .ret).length := by omega
      have hnone : nextRole s b e=none := hnext.symm.trans
        (index_past_end (roles s b) (j+1) (by rw [←return_length_roles]; omega))
      rw [show segStart s b .ret+j+1=
          segStart s b .ret+(seg s b .ret).length by omega,
        ReturnExit.cell_after_return,terminal_next_move s b e hnone]

/-- Full original-ordinal chronology. No certificate or extra assumption is
required: both role identities and both cell identities follow from source. -/
theorem ordinal_edge (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      (roles s b)[j]'(by simpa only [return_length_roles] using hj)=currentRole s b e ∧
      (roles s b)[j+1]?=nextRole s b e ∧
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=spellMove (next s b e) := by
  have hr : j<(roles s b).length := by simpa only [return_length_roles] using hj
  obtain ⟨e,hcurrent,hnext⟩ := ordinal_role_edge s b j hr
  obtain ⟨hc,hn⟩ := cells_of_roles s b j hj e hcurrent hnext
  exact ⟨e,hcurrent,hnext,hc,hn⟩

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem current_input (s : State) (b : Bool) (e : Edge s b) :
    roleInput s b (ReturnChronology.currentRole s b e)=input s b e := by
  cases e <;> rfl

/-- The actual target-role input is exactly the previous output's opposite. -/
theorem next_input (s : State) (b : Bool) (e : Edge s b) (r : ReturnRole s b)
    (hr : ReturnChronology.nextRole s b e=some r) :
    roleInput s b r=(out s b e).opposite := by
  cases e with
  | ordinary i hn hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    change ReturnOrdinary.sourceInput s b ⟨i.val+1,hn⟩=_
    simp only [ReturnOrdinary.sourceInput,Nat.add_eq_zero_iff,one_ne_zero,
      and_false,false_and,if_false]
    exact (ReturnOrdinary.raw_direction_opposite _ i hn).symm
  | intoBridge i hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    rfl
  | outOfBridge i hc =>
    simp only [ReturnChronology.nextRole,Option.some.injEq] at hr
    subst r
    change ReturnOrdinary.sourceInput s b
      ⟨i.val+1,crossing_has_next _ i hc⟩=ym.opposite
    simp only [ReturnOrdinary.sourceInput,Nat.add_eq_zero_iff,one_ne_zero,
      and_false,false_and,if_false]
    have h := ReturnOrdinary.raw_direction_opposite _ i (crossing_has_next _ i hc)
    rw [ReturnOrdinary.crossing_direction _ i hc] at h
    exact h.symm
  | toLo i hl =>
    change none=some r at hr
    cases hr

/-- The original RETURN entrance remembers whether STORE or DOUBLE precedes it. -/
theorem first_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .ret)=(if hasTail s then zm else xm) := by
  cases ht : hasTail s with
  | false =>
    rw [return_start_eq_store_end s b ht,
      Tile.Construction.Prefix.EvenStoreStart.store_start_index,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.store_length]
    have hindex : 8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s b+9)=
        (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
          Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal]
      omega
    rw [hindex]
    change (outDir s b (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=_
    rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.output,ht,xp,xm,
      Direction.opposite,AxisSign.opposite]
  | true =>
    rw [return_start_eq_double_add28 s b ht,
      show segStart s b .double+28=(segStart s b .double+27)+1 by omega]
    change (outDir s b (segStart s b .double+27)).opposite=_
    have hdir : outDir s b (segStart s b .double+27)=zp := by
      exact NativeDouble.source_outDir s b ht (⟨27,by omega⟩ : Fin 28)
    rw [hdir]
    simp [ht,zp,zm,Direction.opposite,AxisSign.opposite]

/-- The semantic head input is the same authentic entrance direction. -/
theorem first_role_input (s : State) (b : Bool) :
    roleInput s b (.path ⟨0,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩)=
      (if hasTail s then zm else xm) := by
  change ReturnOrdinary.sourceInput s b ⟨0,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩=_
  have h := ReturnOrdinary.raw_first_input (step s b).1
    (⟨0,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩) rfl
  cases ht : hasTail s <;> simp [ReturnOrdinary.sourceInput,ht,h]

/-- Actual-source output direction for the very same chronological edge. -/
theorem source_outDir (s : State) (b : Bool) (j : Nat) (e : Edge s b)
    (hc : cell s b (segStart s b .ret+j)=spellMove (current s b e))
    (hn : cell s b (segStart s b .ret+j+1)=spellMove (next s b e)) :
    outDir s b (segStart s b .ret+j)=out s b e := by
  apply outDir_eq
  rw [hc,hn]
  exact edge_geometry s b e

/-- Every designated input is derived from the original preceding occurrence. -/
theorem source_inDir (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    inDir s b (segStart s b .ret+j)=
      roleInput s b ((roles s b)[j]'(by
        simpa only [return_length_roles] using hj)) := by
  cases j with
  | zero =>
    have hp : 0<(roles s b).length := by
      simpa only [return_length_roles] using hj
    obtain ⟨tail,he⟩ := ReturnChronology.roles_prefix s b
    have hh := congrArg (fun xs : List (ReturnRole s b) => xs[0]?) he
    rw [List.getElem?_eq_getElem hp,List.getElem?_cons_zero] at hh
    have hhead := Option.some.inj hh
    change inDir s b (segStart s b .ret)=roleInput s b ((roles s b)[0])
    rw [hhead,first_inDir,first_role_input]
  | succ j =>
    have hp : j<(seg s b .ret).length := by omega
    have hn : j+1<(roles s b).length := by
      simpa only [return_length_roles] using hj
    obtain ⟨e,_,hrole,hcurrent,hnext⟩ := ReturnChronology.ordinal_edge s b j hp
    have ht : ReturnChronology.nextRole s b e=some ((roles s b)[j+1]) :=
      hrole.symm.trans (List.getElem?_eq_getElem hn)
    have hin := next_input s b e _ ht
    have hout := source_outDir s b j e hcurrent hnext
    change (outDir s b (segStart s b .ret+j)).opposite=
      roleInput s b ((roles s b)[j+1])
    rw [hout]
    exact hin.symm

/-- Chronology and original designated input for one authentic source edge. -/
theorem ordinal_edge_proof (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length) :
    ∃ e : Edge s b,
      cell s b (segStart s b .ret+j)=spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=spellMove (next s b e) ∧
      outDir s b (segStart s b .ret+j)=out s b e ∧
      inDir s b (segStart s b .ret+j)=input s b e := by
  obtain ⟨e,hrole,_,hcurrent,hnext⟩ := ReturnChronology.ordinal_edge s b j hj
  refine ⟨e,hcurrent,hnext,source_outDir s b j e hcurrent hnext,?_⟩
  rw [source_inDir s b j hj,hrole,current_input]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges in
theorem solution :
    ∀ (s : State) (b : Bool) (j : Nat)
    (hj : j<(seg s b .ret).length),
    ∃ e : Edge s b,
      cell s b (segStart s b .ret+j)=Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.spellMove (current s b e) ∧
      cell s b (segStart s b .ret+j+1)=Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.spellMove (next s b e) ∧
      outDir s b (segStart s b .ret+j)=out s b e ∧
      inDir s b (segStart s b .ret+j)=input s b e :=
  @Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections.ordinal_edge_proof
end
