-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_positive_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:48:40.035135+00:00
-- url     : https://prove2.me/submissions/9294fa33-65e2-4570-b262-427037d3e10d

import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Definitions.hex_b9.hex_34.Def_Tile_Construction_Prefix_EvenDoubleReturnReceivers
import Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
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
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Infix
import Std.Data.String.ToNat
import Init.Data.Char.Basic
import Init.Data.Option.Basic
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
import Lean.Elab.Tactic
import Mathlib.Computability.Primrec.List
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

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
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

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

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s <;> rfl

/-- **Source state names are injective.** -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | done =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | d0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d0 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | d1 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d1 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | mark p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.mark (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | a i saved p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' saved' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      obtain ⟨hs, h⟩ := bool_sep h
      have hp := bitsChars_inj _ _ (List.cons.inj h).2
      obtain rfl : i = i' := Fin.ext (by omega)
      subst hs
      obtain rfl : p = p' := Subtype.ext hp
      rfl
  | b i p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      simp only [List.cons.injEq, true_and] at h
      obtain rfl : i = i' := Fin.ext (by omega)
      exact congrArg (State.b i) (Subtype.ext (bitsChars_inj _ _ h))
  | body p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.body (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | probe p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.probe (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | ending p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.ending (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') : k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | complete =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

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

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Family.OwnedFrame
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_ne_head
    (words : Finset Word) (options : List Word) (p : Prefix words)
    (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hc : ∀ q, continueState q ≠ .head)
    (hf : ∀ w, finishState w ≠ .head) :
    (symbolStep words options p b output continueState finishState).2 ≠ .head := by
  cases hh : (options.filter (fun w => p.1 ++ [b] <+: w)).head? with
  | none =>
    simp [symbolStep, hh]
  | some w =>
    by_cases hp : p.1 ++ [b] ∈ prefixes words
    · simpa [symbolStep, hh, hp] using hc ⟨p.1 ++ [b], hp⟩
    · simpa [symbolStep, hh, hp] using hf w

/-- **`head` has no predecessor** under the typed Q6SER transition. -/
theorem step_ne_head (s : State) (b : Bool) : (step s b).2 ≠ .head := by
  cases s
  case head => cases b <;> simp [step]
  case bad => simp [step]
  case done => simp [step]
  all_goals
    simp only [step]
    apply symbolStep_ne_head
    · intro q
      simp
    · intro w
      (try dsimp only)
      (try split_ifs) <;> simp

end Step

section Frames

open Tile.Construction.Frames.Frozen

end Frames

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

/-- **Every Q6SER state name begins with `Q6SER.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "Q6SER." ++ r := by
  have key : HeadIn ["Q6SER."] (sourceName s) := by
    cases s <;> simp only [sourceName, ← String.append_assoc, String.reduceAppend] <;> ((
                                                                                           repeat (first
                                                                                               | (exact headIn_of_any (by decide))
                                                                                               | apply HeadIn.append)))
  obtain ⟨p, hp, t, ht⟩ := key
  rcases List.mem_singleton.mp hp with rfl
  refine ⟨String.ofList t, ?_⟩
  calc sourceName s = String.ofList (sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Prefix.EvenStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (sourceName_stem)

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- **The literal list is the generated list.**  The grammar side is normalised by rewriting:
the character lists are concatenated (`List.cons_append`) and each is read back as a string
literal (`String.reduceOfList`); the literal side is only unfolded.  Nothing is decided. -/
theorem restE_chars : restE = restC.map String.ofList := by
  simp only [restE, restC, portsC, rolesC, northC, bridgeC, stateHeadsC, initialsC, wrapC, auxC,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, String.reduceOfList]

theorem ln0E_chars : ln0E = String.ofList ln0C := by rfl

theorem doneE_chars : doneE = String.ofList doneC := by rfl

theorem heads_chars : heads = headsChars.map String.ofList := by
  rw [heads, restE_chars, ln0E_chars, doneE_chars, headsChars, List.map_cons, List.map_cons]

theorem headIn_of_charsAny {H : List (List Char)} {ℓ : String}
    (h : (H.any fun c => c.isPrefixOf ℓ.toList) = true) : HeadIn (H.map String.ofList) ℓ := by
  obtain ⟨c, hc, hpre⟩ := List.any_eq_true.mp h
  refine ⟨String.ofList c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [String.toList_ofList]
  exact List.isPrefixOf_iff_prefix.mp hpre

/-- A label one of whose generated heads is found by evaluation lies under `heads`. -/
theorem evenNs_of_chars {ℓ : String} (h : (headsChars.any fun c => c.isPrefixOf ℓ.toList) = true) :
    EvenNs ℓ := by
  change HeadIn heads ℓ
  rw [heads_chars]
  exact headIn_of_charsAny h

/-- **An even north port is the launch port or is spelled under the station heads.** -/
theorem north_split (g : NorthPort) (h : NorthEven g) :
    (∃ n, g = .lo false .head n) ∨ EvenNs (northPortSpell g) := by
  cases g with
  | lo p s n =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head => exact Or.inl ⟨n, rfl⟩
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | ln p s i =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head =>
      obtain ⟨iv, hi⟩ := i
      have hv : iv = 0 ∨ iv = 1 := by omega
      right
      rcases hv with rfl | rfl
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

/-- The wrapped even north ports are spelled under the wrapped station heads. -/
theorem wrapped_ns (g : NorthPort) (h : NorthEven g) :
    EvenNs (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

theorem backwriteIn_found :
    (headsChars.any fun c => c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteIn.toList) =
        true := by
  decide +kernel

theorem backwriteResume_found :
    (headsChars.any fun c =>
      c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteResume.toList) = true := by
  decide +kernel

theorem backwriteEdge_found :
    (headsChars.any fun c => c.isPrefixOf "c43-r1-edge[Q6SER,backwrite,e,".toList) = true := by
  decide +kernel

theorem complete_found :
    (headsChars.any fun c =>
      c.isPrefixOf (labelSpell (.resetStart false .complete)).toList) = true := by
  decide +kernel

theorem backwriteIn_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteIn :=
  evenNs_of_chars backwriteIn_found

theorem backwriteResume_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteResume :=
  evenNs_of_chars backwriteResume_found

theorem backwriteEdge_ns (k : Nat) : EvenNs (Tile.Construction.Prefix.EvenStation.backwriteEdge
    k) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  exact ((evenNs_of_chars backwriteEdge_found).append _).append _

/-- **The even spelling of an even typed label is the launch port or lies under the station
heads.** -/
theorem evenSpell_split (l : Label) (h : EvenL l) :
    (∃ n, l = .north (.lo false .head n)) ∨ EvenNs (Tile.Construction.Prefix.EvenStation.evenSpell
        l) := by
  cases l with
  | north g =>
    rcases north_split g h with ⟨n, rfl⟩ | h'
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr h'
  | downDown g =>
    right
    cases g with
    | north g' => exact wrapped_ns g' h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port
    · change EvenNs (labelSpell (.guide false s .entrance))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · rename_i i
      change EvenNs (labelSpell (.guide false s (.edge i)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · change EvenNs (labelSpell (.guide false s .fork))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | resetStart p key =>
    replace h : p = false := h
    subst h
    right
    cases key with
    | complete =>
      change EvenNs (labelSpell (.resetStart false .complete))
      exact evenNs_of_chars complete_found
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      change EvenNs (labelSpell (.resetStart false (.dormant s)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleIn false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleOut false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleEdge false s b i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markIn p s =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markIn false s))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markEdge false s i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | backwriteIn => exact Or.inr backwriteIn_ns
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact Or.inr backwriteResume_ns

/-- **A label predicate closed over the even typed spellings and the three detour labels
holds on every face label of every even station piece.** -/
theorem stationPiece_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  have hsp : ∀ {t0 : PhysicalTile 3 Label}, AllEven t0 →
      Tile.Construction.Prefix.EvenStation.spellTile t0 e = some ℓ → P ℓ := by
    intro t0 ht0 hs
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact htyped l (ht0 e l hl)
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_even s b q0 t0 hn
    · exact marker_even _ _ (mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (mem_ite_nil hm)
    cases he
    exact detour_cases P hin hres hedge i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- The same for the stock of the even station family. -/
theorem station_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_cases P htyped hin hres hedge i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- **Every face label of an even station tile is the launch port `lo e head n` or lies under
the station heads.** -/
theorem station_label (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) :
    (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ := by
  refine station_cases
    (fun ℓ => (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ)
    ?_ (Or.inr backwriteIn_ns) (Or.inr backwriteResume_ns)
    (fun k => Or.inr (backwriteEdge_ns k)) t ht e ℓ h
  intro l hl
  rcases evenSpell_split l hl with ⟨n, rfl⟩ | h'
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr h'

end Tile.Construction.Prefix.EvenStationHeads



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | _ => rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'] =
          ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g' ++ [']', ']'] := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Family.OwnedSpellInj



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

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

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

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

theorem spellTile_face (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = (t d).map evenSpell := rfl

/-- `evenSpell` is `labelSpell` except at the two even-private detour ports. -/
theorem evenSpell_cases (l : Label) :
    evenSpell l = labelSpell l ∨ (l = .backwriteIn ∧ evenSpell l = backwriteIn) ∨
      (l = .backwriteResume ∧ evenSpell l = backwriteResume) := by
  cases l <;> simp [evenSpell]

theorem backwriteIn_ofList : backwriteIn = String.ofList backwriteInC := rfl

theorem backwriteResume_ofList : backwriteResume = String.ofList backwriteResumeC := rfl

theorem chars_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) : Tile.Construction.Family.OwnedSpellInjChars.labelChars
        l = cs := by
  have h2 := congrArg String.toList h
  rwa [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at h2

theorem idx_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l =
        Tile.Construction.Family.OwnedSpellInj.labelKey cs := by
  rw [← Tile.Construction.Family.OwnedSpellInj.labelKey_eq, chars_of_spell_eq l cs h]

/-- No typed station label spells the even-private BACKWRITE entry. -/
theorem labelSpell_ne_backwriteIn (l : Label) : labelSpell l ≠ backwriteIn := by
  intro h
  rw [backwriteIn_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

/-- No typed station label spells the even-private BACKWRITE resume. -/
theorem labelSpell_ne_backwriteResume (l : Label) : labelSpell l ≠ backwriteResume := by
  intro h
  rw [backwriteResume_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

theorem backwriteIn_ne_resume : backwriteIn ≠ backwriteResume := by
  intro h
  rw [backwriteIn_ofList, backwriteResume_ofList] at h
  have h2 := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at h2
  exact absurd h2 (by decide)

/-- **The even spelling of typed station labels is injective.** -/
theorem evenSpell_injective : Function.Injective evenSpell := by
  intro l l' h
  rcases evenSpell_cases l with hl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    rcases evenSpell_cases l' with hl' | ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
  · exact Tile.Construction.Family.OwnedSpellInj.labelSpell_injective (hl.symm.trans (h.trans hl'))
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteIn l)
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteResume l)
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteIn l')
  · rfl
  · exact absurd (hl.symm.trans (h.trans hl')) backwriteIn_ne_resume
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteResume l')
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) backwriteIn_ne_resume
  · rfl

/-- A spelled typed tile carries the even spelling of `l` on `d` exactly when the typed
tile carries `l` there. -/
theorem spell_face_iff (t : PhysicalTile 3 Label) (d : Direction 3) (l : Label) :
    spellTile t d = some (evenSpell l) ↔ t d = some l := by
  rw [spellTile_face]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    rw [hl', evenSpell_injective he]
  · intro h
    rw [h]
    rfl

theorem spellTile_blank (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = none ↔ t d = none := by
  rw [spellTile_face]
  simp

/-- Every face label of a detour tile is the entry port, the resume port, or an edge. -/
theorem detour_face (i : Fin detour.length) (d : Direction 3) (L : String)
    (h : detourTile i d = some L) :
    L = backwriteIn ∨ L = backwriteResume ∨ ∃ j, L = backwriteEdge j := by
  unfold detourTile at h
  split_ifs at h <;> cases h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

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

theorem evenEdge_spell (n : Nat) : backwriteEdge n = String.ofList (evenEdgeChars n) := by
  change "c43-r1-edge[Q6SER,backwrite,e," ++ toString n ++ "]" =
    String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ','] ++
      Tile.Construction.Family.OwnedSpellInjChars.natChars n ++ [']'])
  rewrite [String.ofList_append,String.ofList_append,
      Tile.Construction.Family.OwnedSpellInjChars.toString_eq]
  rfl

theorem evenEdge_key (n : Nat) : Tile.Construction.Family.OwnedSpellInj.labelKey (evenEdgeChars n) =
    11 := by
  rfl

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

theorem roles_valid (s : State) (b : Bool) (r : StoreRole) (h : r ∈ roles s b) :
    Valid s b r := by
  simp only [roles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h) | h
  · rcases h with rfl | rfl | rfl <;> trivial
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem store_source_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t))) :
    ∃ r, Valid s b r ∧ t=tile s b r := by
  rw [store_source] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,roles_valid s b r hr,(congrArg Prod.snd he).symm⟩

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Prefix propagation through a right append (no string evaluation). -/
theorem pre_app {p s : String} (x : String) : (∃ r, s = p ++ r) → ∃ r, s ++ x = p ++ r
  | ⟨r, hr⟩ => ⟨r ++ x, by subst hr; exact String.append_assoc⟩

theorem self_pre (s : String) : ∃ r, s = s ++ r := ⟨"", String.append_empty.symm⟩

theorem base_lit : ∃ r, "c43-r1-north[north17[base," = "c43-r1-north[" ++ r :=
  ⟨"north17[base,", by decide⟩

theorem bridge_lit : ∃ r, "c43-r1-north[north17[bridge," = "c43-r1-north[" ++ r :=
  ⟨"north17[bridge,", by decide⟩

theorem north_prefix (g : NorthPort) :
    ∃ suffix, northPortSpell g="c43-r1-north["++suffix := by
  cases g with
  | bridge tr number outgoing =>
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ bridge_lit)))))
  | _ => exact pre_app _ (pre_app _ base_lit)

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

theorem toward_prev (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (prev y i)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  by_cases hl : i.val<14
  · have hp : i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,if_true,input]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=14
  · have he' : i=14 := Fin.ext he
    subst i
    simp [prev,point_eq,input,toward] <;> omega
  · have hp : ¬i.val-1<14 := by omega
    have hc : ((i.val-1:Nat):Int)=(i.val:Int)-1 := by omega
    simp only [prev,h0,if_false,point_eq,hl,hp,input,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega

theorem toward_next (y : Int) (i : Fin 28) :
    toward (doublePoint y i) (next y i)=output i := by
  by_cases hl : i.val<13
  · have hn : i.val+1<28 := by omega
    have h0 : i.val<14 := by omega
    have h1 : i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_true,output,hl]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  by_cases he : i.val=13
  · have he' : i=13 := Fin.ext he
    subst i
    simp [next,point_eq,output,toward] <;> omega
  by_cases hn : i.val+1<28
  · have h0 : ¬i.val<14 := by omega
    have h1 : ¬i.val+1<14 := by omega
    simp only [next,hn,↓reduceDIte,point_eq,h0,h1,if_false,output,hl,he]
    simp only [toward]
    split_ifs <;> first | rfl | omega
  · have he' : i=27 := Fin.ext (by have hb := i.isLt; omega)
    subst i
    simp [next,point_eq,output,toward] <;> omega

theorem input_ne_output (i : Fin 28) : input i ≠ output i := by
  unfold input output
  split_ifs <;> simp_all [xp,xm,zp,zm] <;> omega

theorem tile_eq (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i=tile2 (input i) (inputPort s b i) (output i) (query s b i) := by
  funext d
  change (if d=toward (doublePoint (height s b+1) i) (prev (height s b+1) i)
    then some (inputPort s b i)
    else if d=toward (doublePoint (height s b+1) i) (next (height s b+1) i)
      then some (query s b i) else none)=_
  rw [toward_prev,toward_next]
  rfl

theorem output_face (s : State) (b : Bool) (i : Fin 28) :
    doubleTile s b i (output i)=some (query s b i) := by
  rw [tile_eq]
  simp [tile2,Ne.symm (input_ne_output i)]

theorem tile_support (s : State) (b : Bool) (i : Fin 28) (d : Direction 3)
    (h : doubleTile s b i d ≠ none) : d=input i ∨ d=output i := by
  rw [tile_eq] at h
  unfold tile2 at h
  split_ifs at h with hi ho
  · exact Or.inl hi
  · exact Or.inr ho
  · exact (h rfl).elim

/-- The internal label preserves its Fin 29 source type; only indices 0..26 occur. -/
theorem query_internal (s : State) (b : Bool) (i : Fin 28) (hi : i.val<27) :
    query s b i=.doubleEdge false s b ⟨i.val,by omega⟩ := by
  simp [query,show i.val+1<28 by omega]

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

theorem start_index (s : State) (b : Bool) :
    segStart s b .double=8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s
        b+9) := by
  simp only [segStart,before,List.length_append]
  rw [show (seg s b .reader).length=8 from Tile.Construction.Prefix.EvenStoreStart.store_start_index
      s b,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.store_length]

theorem source_inDir (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    inDir s b (segStart s b .double+i.val)=input i := by
  by_cases h0 : i.val=0
  · have he : i=0 := Fin.ext h0
    subst i
    simp only [start_index,Fin.val_zero]
    have hindex : 8+(Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.count s b+9)+0=
        (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
          Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)+1 := by
      simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal]; omega
    rw [hindex]
    change (outDir s b (8+Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.ordinal s b
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole.last)).opposite=input 0
    rw [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.role_outDir s b .last trivial]
    simp [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.output,ht,input,zm,zp,
      Direction.opposite,AxisSign.opposite]
  · have hp : i.val-1<28 := by have hb := i.isLt; omega
    have hindex : segStart s b .double+i.val=(segStart s b .double+(i.val-1))+1 := by omega
    rw [hindex]
    change (outDir s b (segStart s b .double+(i.val-1))).opposite=input i
    rw [source_outDir s b ht ⟨i.val-1,hp⟩]
    unfold output input
    split_ifs <;> simp_all [xp,xm,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

theorem source_support (s : State) (b : Bool) (ht : hasTail s=true) (i : Fin 28) :
    Support s b (segStart s b .double+i.val) := by
  intro d hd
  rw [source_spec s b ht i] at hd
  have htyped : doubleTile s b i d≠none := (spellTile_blank _ _).not.mp hd
  rcases tile_support s b i d htyped with hi | ho
  · exact Or.inl (hi.trans (source_inDir s b ht i).symm)
  · exact Or.inr (Or.inl (ho.trans (source_outDir s b ht i).symm))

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

theorem noDouble_contra (s : State) (b : Bool) (i : Fin 29)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hn : NoDouble t)
    (hf : t d=some (.doubleEdge false s b i)) : False := by
  have h := hn d
  rw [hf] at h
  simp [edgeKey] at h

theorem wrap_noDouble (s : State) (t : PhysicalTile 3 Label) (hn : NoDouble t) :
    NoDouble (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases he : t d <;> simp [he,edgeKey]
  · exact hn d

theorem raw_reader_noDouble (s : State) (b : Bool) (r : Role) :
    NoDouble (rawTile false s b r) := by
  intro d
  cases r <;> simp only [rawTile]
  all_goals try split_ifs
  all_goals rfl

theorem reader_noDouble (s : State) (b : Bool) (r : Role) : NoDouble (reader s b r) := by
  have down (v : Option Label) : (v.map Label.downDown).bind edgeKey=none := by
    cases v <;> rfl
  intro d
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact raw_reader_noDouble s b r d
  · unfold readerTile
    split_ifs
    · rfl
    · rfl
    · exact down _
    · exact raw_reader_noDouble s b r d

theorem store_input_noDouble (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    edgeKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort s b r)=none := by
  cases r <;>
    simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_query_noDouble (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    edgeKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;>
    simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_noDouble (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoDouble (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noDouble s b r
  · exact store_query_noDouble s b r
  · rfl

theorem nativeReturn_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hn : NoDouble t) :
    NoDouble (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t hn d

theorem return_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedReturnPiece false s b) :
    NoDouble (nativeReturnTile false s b q t) := by
  apply nativeReturn_noDouble
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hm
  dsimp only at he
  have hn : NoDouble (shiftedReturnTile false s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with he | he
    · cases he; exact hn
    · cases he
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases he; exact hn

theorem nativeLo_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hn : NoDouble t) : NoDouble (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noDouble s t hn d

theorem lo_source_noDouble (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoDouble (nativeLoTile false s b q t) := by
  apply nativeLo_noDouble
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noDouble (s : State) (i : Fin 90) :
    NoDouble (Tile.Construction.Prefix.Tail.markerTile false s i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
      Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noDouble (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDouble (firstGuideTile false s b q (Tile.Construction.Prefix.Guide.guideTile false
        (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Tile.Construction.Prefix.Guide.guideTile
  split_ifs <;> rfl

theorem fork_noDouble (s : State) (b : Bool) : NoDouble (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- An edge occurrence comes from the actual even DOUBLE source component.
Every other native component is excluded after its original patch. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    (∃ i : Fin 28,t=doubleTile s b i) ∨ NoDouble t := by
  simp only [Tile.Construction.Prefix.EvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noDouble s b r
  · right
    obtain ⟨r,hr,rfl⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.store_source_cases
        s b q t hs
    exact store_noDouble s b r
  · left
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      exact ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact return_source_noDouble s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_source_noDouble s b q0 t0 hm

/-- Symbolic inversion retains the original state, read bit, and source ordinal.
No source tile or state product is enumerated. -/
theorem edge_occurrence (s s' : State) (b b' : Bool)
    (i : Fin 29) (j : Fin 28) (d : Direction 3)
    (hf : doubleTile s' b' j d=some (.doubleEdge false s b i)) :
    s'=s ∧ b'=b ∧ ((j.val=i.val+1 ∧ d=input j) ∨ (j.val=i.val ∧ d=output j)) := by
  rw [tile_eq] at hf
  by_cases hin : d=input j
  · simp only [tile2,hin,if_true] at hf
    by_cases hz : j.val=0
    · simp [inputPort,hz] at hf
    · simp only [inputPort,hz,if_false,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
      obtain ⟨hs,hb,hi⟩ := hf
      have hv := congrArg Fin.val hi
      exact ⟨hs,hb,Or.inl ⟨by simp only at hv; omega,hin⟩⟩
  · by_cases hout : d=output j
    · simp only [tile2,if_neg hin] at hf
      simp only [if_pos hout] at hf
      by_cases hz : j.val+1<28
      · simp only [query,hz,if_true,Option.some.injEq,Label.doubleEdge.injEq,true_and] at hf
        obtain ⟨hs,hb,hi⟩ := hf
        have hv := congrArg Fin.val hi
        exact ⟨hs,hb,Or.inr ⟨hv,hout⟩⟩
      · simp [query,hz] at hf
    · simp [tile2,hin,hout] at hf

theorem typed_internal_receiver (s s' : State) (b b' : Bool)
    (i : Fin 28) (hi : i.val<27) (j : Fin 28)
    (hf : doubleTile s' b' j (output i).opposite=some (query s b i)) :
    doubleTile s' b' j=doubleTile s b ⟨i.val+1,by omega⟩ := by
  rw [query_internal s b i hi] at hf
  obtain ⟨hs,hb,hj⟩ := edge_occurrence s s' b b' ⟨i.val,by omega⟩ j _ hf
  subst s'; subst b'
  rcases hj with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=(⟨i.val+1,by omega⟩ : Fin 28) := Fin.ext hv
    rw [he]
  · have he : j=i := Fin.ext hv
    rw [he] at hd
    exact False.elim (Direction.opposite_ne_self _ hd)

theorem detour_no_edge (s : State) (b : Bool) (i : Fin 29)
    (j : Fin Tile.Construction.Prefix.EvenStation.detour.length) (d : Direction 3) :
    Tile.Construction.Prefix.EvenStation.detourTile j d≠some
        (evenSpell (.doubleEdge false s b i)) := by
  intro hf
  rcases detour_face j d _ hf with he | he | ⟨n,he⟩
  · exact labelSpell_ne_backwriteIn (.doubleEdge false s b i) he
  · exact labelSpell_ne_backwriteResume (.doubleEdge false s b i) he
  · change Tile.Construction.Prefix.Spelling.labelSpell (.doubleEdge false s b i)=_ at he
    rw [Tile.Construction.Prefix.EvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
        String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,
        Tile.Construction.Prefix.EvenStoreStart.evenEdge_key] at hk
    simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk

theorem station_internal_receiver (s s' : State) (b b' : Bool)
    (i : Fin 28) (hi : i.val<27) (m : PhysicalMove 3 String)
    (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s' b')
    (hf : m.2 (output i).opposite=some (evenSpell (query s b i))) :
    m.2=spellTile (doubleTile s b ⟨i.val+1,by omega⟩) := by
  have hq := query_internal s b i hi
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · rcases native_source_cases s' b' q t hn with ⟨j,rfl⟩ | hn
      · exact congrArg spellTile (typed_internal_receiver s s' b b' i hi j typed)
      · rw [hq] at typed
        exact (noDouble_contra s b _ t _ hn typed).elim
    · split_ifs at hmark
      · obtain ⟨j,hj,he⟩ := List.mem_map.mp hmark
        cases he
        rw [hq] at typed
        exact (noDouble_contra s b _ _ _ (marker_noDouble (step s' b').2 j) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨j,hj,he⟩ := List.mem_map.mp hd
      cases he
      rw [hq] at hf
      exact (detour_no_edge s b _ j _ hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rw [hq] at typed
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨j,hj,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (noDouble_contra s b _ _ _ (guide_noDouble s' b' _ j) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (noDouble_contra s b _ _ _ (fork_noDouble s' b') typed).elim

/-- Whole even station family receiver for every real internal DOUBLE edge. -/
theorem family_internal_receiver (s : State) (b : Bool)
    (i : Fin 28) (hi : i.val<27) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (output i).opposite=some (evenSpell (query s b i))) :
    t=spellTile (doubleTile s b ⟨i.val+1,by omega⟩) := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_internal_receiver s s' b b' i hi _ (List.getElem_mem hj) hf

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

theorem returnPoints_cons (w : Bool) :
    returnPoints false w = (3,sourceStoreY w,0) :: tailPoints w := by
  cases w <;> simp [returnPoints,evenReturnPoints,tailPoints]

/-- No point after the source head is translated to the native return site. -/
theorem tail_not_start (w : Bool) (p : Pt) (hp : p ∈ tailPoints w) :
    northShift (sourceStoreY w) (pos p.1 p.2.1 p.2.2) ≠
      pos 3 (sourceStoreY w+1) 0 := by
  intro he
  have hx := congrArg (fun q : Position 3 => q 0) he
  have hy := congrArg (fun q : Position 3 => q 1) he
  have hz := congrArg (fun q : Position 3 => q 2) he
  simp only [tailPoints,List.mem_append,or_assoc] at hp
  rcases hp with hr | ht | hd | hb
  · cases w with
    | false => simp at hr
    | true =>
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · cases w <;> norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hy
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx

/-- Only source index zero can occupy the native return entrance. -/
theorem return_first_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hq : northShift (sourceStoreY w)
      (pos (returnPoint false w i).1 (returnPoint false w i).2.1
        (returnPoint false w i).2.2) = pos 3 (sourceStoreY w+1) 0) :
    i.val=0 := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => rfl
  | succ n =>
    have hn : n < (tailPoints w).length := by
      simpa only [returnPoints_cons,List.length_cons,Nat.succ_lt_succ_iff] using hi
    have he : returnPoint false w ⟨n+1,hi⟩ = (tailPoints w)[n] := by
      simp only [returnPoint,returnPoints_cons,List.getElem_cons_succ]
    rw [he] at hq
    exact (tail_not_start w _ (List.getElem_mem hn) hq).elim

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
theorem return_start_eq_double_end (s : State) (b : Bool) :
    segStart s b .ret=segStart s b .double+(seg s b .double).length := by
  simp only [segStart,before,List.length_append]

/-- All twenty-eight original DOUBLE occurrences precede the RETURN head. -/
theorem return_start_eq_double_add28 (s : State) (b : Bool) (ht : hasTail s=true) :
    segStart s b .ret=segStart s b .double+28 := by
  rw [return_start_eq_double_end,double_segment_length s b ht]

/-- Generic head indexing, with its actual source bound derived from the prefix. -/
theorem segment_first_cell (s : State) (b : Bool) (X : Seg)
    (m : PhysicalMove 3 String) (rest : List (PhysicalMove 3 String))
    (hp : seg s b X=m::rest) : cell s b (segStart s b X)=m := by
  have hi : 0<(seg s b X).length := by rw [hp]; simp
  have hc := cell_seg s b X 0 hi
  simpa only [Nat.add_zero,hp,List.getElem_cons_zero] using hc

/-- The native, shifted RETURN source always begins with the installed returnFirst. -/
theorem return_segment_prefix (s : State) (b : Bool) :
    ∃ rest,seg s b .ret=spellMove (returnFirst s b)::rest := by
  obtain ⟨rest,he⟩ := return_prefix s b
  refine ⟨spellMoves rest,?_⟩
  simp only [seg,he,spellMoves,List.map_cons,spellMove]

/-- First RETURN cell, retaining both written-bit cases and the actual native patch. -/
theorem return_first_cell (s : State) (b : Bool) :
    cell s b (segStart s b .ret)=spellMove (returnFirst s b) := by
  obtain ⟨rest,he⟩ := return_segment_prefix s b
  exact segment_first_cell s b .ret _ rest he

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre north_prefix)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem not_launch (s : State) (b : Bool) (p : Port) (n : Nat) :
    label s b p ≠ .north (.lo false .head n) := by
  cases p with
  | doubleEdge i => intro h; cases h
  | doubleOut => intro h; cases h
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | lo =>
      cases hs : hasTail s <;>
        simp [label, wrapped, hs, Tile.Construction.Family.OwnedFrame.step_ne_head s b]

theorem not_head (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p) ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  intro he
  have typed : label s b p = .north (.ln false .head 0) := evenSpell_injective he
  cases p with
  | doubleEdge i => cases typed
  | doubleOut => cases typed
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | lo =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed

/-- Typed constructors avoid dynamic string reduction at the spelling boundary. -/
theorem port_spells (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p)=Tile.Construction.Prefix.Spelling.labelSpell (label s b p) := by
  cases p with
  | doubleEdge i => rfl
  | doubleOut => rfl
  | ret i =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | bridge outgoing =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | lo =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- A four-prefix grammar, propagated only through append associativity. -/
theorem «prefix» (s : State) (b : Bool) (p : Port) :
    (∃ r, evenSpell (label s b p) = "c43-r1-edge[Q6SER,double-store," ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-Q6SER-double-out[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-north[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "z9-down[z9-down[" ++ r) := by
  rw [port_spells]
  cases p with
  | doubleEdge i =>
      left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (pre_app _ (pre_app _ (self_pre "c43-r1-edge[Q6SER,double-store,"))))))))
  | doubleOut =>
      right; left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-Q6SER-double-out["))))))
  | ret i =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.returnPath (transition false s b) i)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell
            (.returnPath (transition false s b) i) ++ "]]",String.append_assoc⟩
  | bridge outgoing =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.bridge (transition false s b) 1 outgoing)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell
            (.bridge (transition false s b) 1 outgoing) ++ "]]",String.append_assoc⟩
  | lo =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.lo false (step s b).2 0)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell (.lo false (step s b).2 0) ++
              "]]",
            String.append_assoc⟩

theorem not_done (s : State) (b : Bool) (p : Port) :
    ¬ HeadIn [doneE] (evenSpell (label s b p)) := by
  rcases «prefix» s b p with ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- Namespace facts are derived from an actual original source face. -/
theorem evenNs (s : State) (b : Bool) (p : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (d : Direction 3) (hf : t d = some (evenSpell (label s b p))) :
    EvenNs (evenSpell (label s b p)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label t ht d _ hf with ⟨n, he⟩ | hns
  · exact (not_launch s b p n (evenSpell_injective he)).elim
  · exact hns

/-- Shared lift. Concrete segment theorems discharge the family premise internally. -/
theorem receiver (turn : Fin 4) (s : State) (b : Bool) (p : Port)
    (t next : PhysicalTile 3 String) (d : Direction 3)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hs : t d = some (evenSpell (label s b p)))
    (hfamily : ∀ y ∈ Tile.Construction.Prefix.EvenStation.family.stock,
      y d.opposite = some (evenSpell (label s b p)) → y = next)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn d).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (label s b p)))) :
    u = Tile.Construction.Frames.Frozen.tile turn next := by
  have hf' : u (turnJ turn d.opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (label s b p))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn t ht d _ hs
    (evenNs s b p t ht d hs) d.opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hmem, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) (hfamily y hmem hface))
  · exact (not_done s b p hdone).elim
  · exact (not_head s b p hhead).elim

/-- A two-face original occurrence needs no additional positive-contact certificate. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hsupport : ∀ d, (cell s b k).2 d ≠ none →
      d = inDir s b k ∨ d = outDir s b k)
    (hreceiver : ∀ u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock,
      u (turnJ turn (outDir s b k)).opposite =
        ((cell s b k).2 (outDir s b k)).map (Tile.Construction.Frames.Frozen.label turn) →
      u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b k).2) u e) :
    e = turnJ turn (inDir s b k) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have hnonblank : (cell s b k).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases hsupport d hnonblank with hin | hout
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    right
    constructor
    · apply hreceiver u hu
      rw [tile_face] at hs
      exact hf.trans hs.symm
    · change (turnJ turn (outDir s b k)).opposite = turnJ turn (outDir s b k).opposite
      exact (turnJ_opp turn (outDir s b k)).symm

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

theorem no_tail_contra (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (d : Direction 3) (hn : NoTail t) (hf : t d=some (.doubleOut false s b)) : False := by
  have h := hn d
  rw [hf] at h
  cases h

theorem wrap_noTail (s : State) (t : PhysicalTile 3 Label) (h : NoTail t) :
    NoTail (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht,tailKey]
  · exact h d

theorem raw_reader_noTail (s : State) (b : Bool) (r : Role) :
    NoTail (rawTile false s b r) := by
  intro d
  cases r <;> simp only [rawTile]
  all_goals try split_ifs
  all_goals rfl

theorem down_noTail (v : Option Label) :
    (v.map Label.downDown).bind tailKey=none := by
  cases v <;> rfl

theorem reader_noTail (s : State) (b : Bool) (r : Role) :
    NoTail (Tile.Construction.Prefix.EvenStation.reader s b r) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact raw_reader_noTail s b r d
  · unfold readerTile
    split_ifs
    · rfl
    · rfl
    · exact down_noTail _
    · exact raw_reader_noTail s b r d

theorem store_noTail (s : State) (b : Bool) (r : StoreRole) :
    NoTail (tile s b r) := by
  intro d
  cases r <;> simp only [tile,tile2,inputPort,query,wrapped]
  all_goals split_ifs <;> rfl

theorem nativeLo_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoTail t) : NoTail (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noTail s t ht d

theorem lo_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoTail (nativeLoTile false s b q t) := by
  apply nativeLo_noTail
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noTail (s : State) (i : Fin 90) :
    NoTail (Tile.Construction.Prefix.Tail.markerTile false s i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
      Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noTail (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoTail (firstGuideTile false s b q (Tile.Construction.Prefix.Guide.guideTile false (step s b).2
        i)) := by
  intro d
  unfold firstGuideTile Tile.Construction.Prefix.Guide.guideTile
  split_ifs <;> rfl

theorem fork_noTail (s : State) (b : Bool) : NoTail (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- Actual even native components, with original RETURN source membership retained. -/
theorem native_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : TypedCase s b t := by
  simp only [Tile.Construction.Prefix.EvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact Or.inr (Or.inr (reader_noTail s b r))
  · obtain ⟨r,hr,he⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.store_source_cases s
      b q t hs
    rw [he]
    exact Or.inr (Or.inr (store_noTail s b r))
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      exact Or.inl ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact Or.inr (Or.inl ⟨q0,t0,hm,rfl⟩)
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact Or.inr (Or.inr (lo_noTail s b q0 t0 hm))

/-- The original shifted source before the native patch carries only north ports. -/
theorem shiftedReturn_noTail (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) : NoTail t := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : NoTail (shiftedReturnTile false s b i) := by
    intro d
    unfold shiftedReturnTile returnTile
    split_ifs <;> rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact hn
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact hn

/-- A source occurrence at the native return site is exactly source index zero.
The conditional inserted bridge has z=3 and cannot occupy that site. -/
theorem return_at_start (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b)
    (hq : q=returnSite s b) : nativeReturnTile false s b q t=(returnFirst s b).2 := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  have hn : ∀ (he : (northShift (sourceStoreY (step s b).1)
      (pos (returnPoint false (step s b).1 i).1 (returnPoint false (step s b).1 i).2.1
        (returnPoint false (step s b).1 i).2.2),shiftedReturnTile false s b i)=(q,t)),
      nativeReturnTile false s b q t=(returnFirst s b).2 := by
    intro he
    cases he
    have hz := Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.return_first_index
        (step s b).1 i hq
    have hei : i=(⟨0,return_count_pos _⟩ : Fin (returnPoints false (step s b).1).length) :=
      Fin.ext hz
    subst i
    rfl
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · exact hn hm.symm
    · cases hm
      have hz := congrArg (fun p : Position 3 => p 2) hq
      simp [returnBridge,returnSite,pos] at hz
  · exact hn hm.symm

/-- The actual native doubleOut patch recovers state, bit, source site and full tile. -/
theorem return_tail_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s' b')
    (hf : nativeReturnTile false s' b' q t zm=some (.doubleOut false s b)) :
    nativeReturnTile false s' b' q t=(returnFirst s b).2 := by
  have hn := wrap_noTail s' t (shiftedReturn_noTail s' b' q t h) zm
  by_cases hs : hasTail s'=true
  · by_cases hq : q=returnSite s' b'
    · have he : s'=s ∧ b'=b := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      obtain ⟨hss,hbb⟩ := he
      subst s'
      subst b'
      exact return_at_start s b q t h hq
    · have he : wrapNative s' t zm=some (.doubleOut false s b) := by
        simpa [nativeReturnTile,hs,hq,zm,xm] using hf
      rw [he] at hn
      cases hn
  · have he : wrapNative s' t zm=some (.doubleOut false s b) := by
      simpa [nativeReturnTile,hs,zm,xm] using hf
    rw [he] at hn
    cases hn

/-- The original terminal DOUBLE emits upward, so cannot receive its own port downward. -/
theorem double_no_tail_return (s s' : State) (b b' : Bool) (i : Fin 28)
    (hf : Tile.Construction.Prefix.EvenStation.doubleTile s' b' i zm=some (.doubleOut false s b)) :
        False := by
  rw [NativeDouble.tile_eq] at hf
  by_cases hin : zm=NativeDouble.input i
  · simp only [tile2,if_pos hin] at hf
    by_cases hzero : i.val=0 <;> simp [NativeDouble.inputPort,hzero] at hf
  · by_cases hout : zm=NativeDouble.output i
    · simp only [tile2,if_neg hin,if_pos hout] at hf
      by_cases hi : i.val+1<28
      · simp [NativeDouble.query,hi] at hf
      · have hv : i.val=27 := by have := i.isLt; omega
        have he : i=(27 : Fin 28) := Fin.ext hv
        subst i
        simp [NativeDouble.output,zm,zp] at hout
    · simp only [tile2,if_neg hin,if_neg hout] at hf
      cases hf

theorem typed_receiver (s s' : State) (b b' : Bool) (t : PhysicalTile 3 Label)
    (ht : TypedCase s' b' t) (hf : t zm=some (.doubleOut false s b)) :
    t=(returnFirst s b).2 := by
  rcases ht with ⟨i,rfl⟩ | ⟨q0,t0,hm,rfl⟩ | hn
  · exact (double_no_tail_return s s' b b' i hf).elim
  · exact return_tail_unique s s' b b' q0 t0 hm hf
  · exact (no_tail_contra s b t zm hn hf).elim

/-- String-only detour edges cannot spell the original typed tail-return port. -/
theorem detour_no_tail (s : State) (b : Bool)
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (d : Direction 3) :
    Tile.Construction.Prefix.EvenStation.detourTile i d≠some
        (evenSpell (.doubleOut false s b)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · exact labelSpell_ne_backwriteIn _ he
  · exact labelSpell_ne_backwriteResume _ he
  · change Tile.Construction.Prefix.Spelling.labelSpell (.doubleOut false s b)=_ at he
    rw [Tile.Construction.Prefix.EvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
        String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,
        Tile.Construction.Prefix.EvenStoreStart.evenEdge_key] at hk
    simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk

/-- No native/marker/guide/fork/detour source other than the original RETURN
head accepts doubleOut on zm. Source state and read bit remain arbitrary. -/
theorem station_receiver (s s' : State) (b b' : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s' b')
    (hf : m.2 zm=some (evenSpell (.doubleOut false s b))) :
    m.2=spellTile (returnFirst s b).2 := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact congrArg spellTile (typed_receiver s s' b b' t (native_cases s' b' q t hn) typed)
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_tail_contra s b _ _ (marker_noTail (step s' b').2 i) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_tail s b i _ hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_tail_contra s b _ _ (guide_noTail s' b' _ i) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_tail_contra s b _ _ (fork_noTail s' b') typed).elim

/-- Full-tile family receiver for the authentic final DOUBLE output.
No tail, same-state, index-zero, source-site or component premise is supplied. -/
theorem family_receiver (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : t zm=some (evenSpell (.doubleOut false s b))) :
    t=spellTile (returnFirst s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_receiver s s' b b' _ (List.getElem_mem hj) hf

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Tail presence is recovered from an actual DOUBLE ordinal. -/
theorem double_hasTail (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) : hasTail s = true := by
  cases ht : hasTail s with
  | false => rw [double_segment_empty s b ht] at hi; simp at hi
  | true => rfl

theorem double_source_mem (s : State) (b : Bool) (ht : hasTail s = true)
    (i : Fin 28) : spellTile (doubleTile s b i) ∈
        Tile.Construction.Prefix.EvenStation.family.stock := by
  have hk := segStart_le s b .double i.val
    (by rw [double_segment_length s b ht]; exact i.isLt)
  have hm := cell_mem s b (segStart s b .double + i.val) hk
  rw [NativeDouble.source_spec s b ht i] at hm
  exact hm

/-- Original internal DOUBLE receivers over the repaired whole-star stock. -/
theorem double_internal_role_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (i : Fin 28) (hi : i.val < 27)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (NativeDouble.output i)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (NativeDouble.query s b i)))) :
    u = Tile.Construction.Frames.Frozen.tile turn (spellTile
        (doubleTile s b ⟨i.val + 1, by omega⟩)) := by
  let p : Transfer.Port := .doubleEdge ⟨i.val, by omega⟩
  have hquery : NativeDouble.query s b i = Transfer.label s b p :=
    NativeDouble.query_internal s b i hi
  apply Transfer.receiver turn s b p (spellTile (doubleTile s b i))
    (spellTile (doubleTile s b ⟨i.val + 1, by omega⟩)) (NativeDouble.output i)
    (double_source_mem s b ht i)
  · rw [← hquery]
    exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b i)
  · intro y hy hface
    rw [← hquery] at hface
    exact NativeDouble.family_internal_receiver s b i hi y hy hface
  · exact hu
  · simpa only [hquery] using hf

/-- Actual-source-output form for the twenty-seven internal DOUBLE edges. -/
theorem double_internal_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i + 1 < (seg s b .double).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .double + i))).opposite =
      ((cell s b (segStart s b .double + i)).2
        (outDir s b (segStart s b .double + i))).map (Tile.Construction.Frames.Frozen.label turn)) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i + 1)).2 := by
  have ht := double_hasTail s b i (by omega)
  rw [double_segment_length s b ht] at hi
  let j : Fin 28 := ⟨i, by omega⟩
  have hj : j.val < 27 := by dsimp only [j]; omega
  have hdir : outDir s b (segStart s b .double+i)=NativeDouble.output j :=
    NativeDouble.source_outDir s b ht j
  have hcell : cell s b (segStart s b .double+i)=NativeDouble.spelledMove s b j :=
    NativeDouble.source_spec s b ht j
  have hface : (cell s b (segStart s b .double+i)).2
      (outDir s b (segStart s b .double+i))=
      some (evenSpell (NativeDouble.query s b j)) := by
    rw [hdir,hcell]
    exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b j)
  have hf' : u (turnJ turn (NativeDouble.output j)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (NativeDouble.query s b j))) := by
    rw [hface,Option.map_some,hdir] at hf
    exact hf
  have hr := double_internal_role_receiver turn s b ht j hj u hu hf'
  rw [show segStart s b .double + i + 1 = segStart s b .double + (i + 1) by omega,
    NativeDouble.source_spec s b ht ⟨i + 1, by omega⟩]
  exact hr

theorem double_two_face_support (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) :
    ∀ d, (cell s b (segStart s b .double + i)).2 d ≠ none →
      d = inDir s b (segStart s b .double + i) ∨
      d = outDir s b (segStart s b .double + i) := by
  have ht := double_hasTail s b i hi
  rw [double_segment_length s b ht] at hi
  have hs := NativeDouble.source_support s b ht ⟨i, hi⟩
  intro d hd
  rcases hs d hd with hin | hout | ⟨hbad, _⟩
  · exact Or.inl hin
  · exact Or.inr hout
  · rw [NativeDouble.start_index] at hbad
    omega

/-- Last DOUBLE output at its original upward face, over the whole-star stock. -/
theorem double_last_role_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (.doubleOut false s b)))) :
    u = Tile.Construction.Frames.Frozen.tile turn
      (spellTile (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s
          b).2) := by
  apply Transfer.receiver turn s b .doubleOut (spellTile (doubleTile s b 27))
    (spellTile (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst s b).2) zp
    (double_source_mem s b ht 27)
  · exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b 27)
  · intro y hy hface
    exact NativeTailReturn.family_receiver s b y hy hface
  · exact hu
  · exact hf

/-- The last original DOUBLE tile feeds the first original RETURN tile. -/
theorem last_double_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (ht : hasTail s = true) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (.doubleOut false s b)))) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .ret)).2 := by
  rw [return_first_cell]
  exact double_last_role_receiver turn s b ht u hu hf

/-- Every DOUBLE output has its exact chronological whole-star receiver.
The tail condition is derived from the original segment's ordinal bound. -/
theorem double_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .double).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .double + i))).opposite =
      ((cell s b (segStart s b .double + i)).2
        (outDir s b (segStart s b .double + i))).map (Tile.Construction.Frames.Frozen.label turn)) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i + 1)).2 := by
  by_cases hn : i + 1 < (seg s b .double).length
  · exact double_internal_output_receiver turn s b i hn u hu hf
  · have ht := double_hasTail s b i hi
    rw [double_segment_length s b ht] at hi hn
    have he : i = 27 := by omega
    subst i
    have hdir : outDir s b (segStart s b .double+27)=zp := by
      exact NativeDouble.source_outDir s b ht (⟨27,by omega⟩ : Fin 28)
    have hcell : cell s b (segStart s b .double+27)=
        NativeDouble.spelledMove s b (27 : Fin 28) :=
      NativeDouble.source_spec s b ht (27 : Fin 28)
    have hface : (cell s b (segStart s b .double+27)).2
        (outDir s b (segStart s b .double+27))=
        some (evenSpell (.doubleOut false s b)) := by
      rw [hdir,hcell]
      exact (spell_face_iff _ _ _).mpr (NativeDouble.output_face s b 27)
    have hf' : u (turnJ turn zp).opposite =
        some (Tile.Construction.Frames.Frozen.label turn (evenSpell (.doubleOut false s b))) := by
      rw [hface,Option.map_some,hdir] at hf
      exact hf
    rw [show segStart s b .double + 27 + 1 = segStart s b .double + 28 by omega,
      ← return_start_eq_double_add28 s b ht]
    exact last_double_output_receiver turn s b ht u hu hf'

/-- Full original DOUBLE positive-contact split, including its RETURN hand-off. -/
theorem double_positive_contact_proof (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .double).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .double + i)) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .double + i + 1))) :=
  Transfer.positive_contact turn s b (segStart s b .double + i)
    (double_two_face_support s b i hi)
    (fun v hv hface => double_output_receiver turn s b i hi v hv hface)
    u e hu hp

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

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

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

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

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

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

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
theorem solution :
    ∀ (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .double).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i)).2) u e),
    e = turnJ turn (inDir s b (segStart s b .double + i)) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .double + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .double + i + 1))) :=
  @Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_positive_contact_proof
end
