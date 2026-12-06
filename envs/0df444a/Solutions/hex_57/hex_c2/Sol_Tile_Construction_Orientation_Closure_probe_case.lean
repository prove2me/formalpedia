-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.probe_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T05:39:57.729389+00:00
-- url     : https://prove2.me/submissions/df834360-6314-4b24-b174-6ced564bc490

import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_9d.hex_2d.Thm_Tile_Construction_Probe_Terminal_star_seam_receiver
import Theorems.hex_d5.hex_92.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_reset_port_headIn
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
import Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
import Theorems.hex_66.hex_36.Thm_Tile_Construction_Family_ProbeTailFCombinedTransport_probe_absent
import Theorems.hex_74.hex_2e.Thm_Tile_Construction_Family_ProbeTailOwnForeign_foreign_absent
import Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem
import Theorems.hex_97.hex_62.Thm_Tile_Construction_Probe_TailOwnPlatform_recv_z10b
import Theorems.hex_25.hex_60.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_q6e_fibre_mem
import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Data.List.Basic
import Mathlib.Tactic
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
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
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
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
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
import Mathlib.Data.List.Infix
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Nat.Nth
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic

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

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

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
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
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
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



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

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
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

end Tile.Construction.Prefix.ProbeFamily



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

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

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

end Tile.Construction.Family.OwnedSpellInjFree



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

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFree (Free fldB free_append free_of_all free_bool)

open Tile.Construction.Family.OwnedSpellInjFields (nth field_sep nat_sep parity_sep bool_sep dir_inj)

/-- The two source grammars use the same recursive bit-word encoding. -/
theorem bitsChars_eq : ∀ w : List Bool,
    bitsChars w = Tile.Construction.Family.OwnedSpellInjChars.bitsChars w
  | [] => rfl
  | false :: xs => by
      change '0' :: bitsChars xs = '0' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]
  | true :: xs => by
      change '1' :: bitsChars xs = '1' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]

theorem free_probe_bits (w : List Bool) : Free (bitsChars w) := by
  rw [bitsChars_eq]
  exact Tile.Construction.Family.OwnedSpellInjFree.free_bits w

theorem bits_inj (w w' : List Bool) (h : bitsChars w = bitsChars w') : w = w' := by
  rw [bitsChars_eq, bitsChars_eq] at h
  exact Tile.Construction.Family.OwnedSpellInjFields.bitsChars_inj w w' h

/-- PROBE names consist entirely of characters outside the field delimiters. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_probe_bits _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s with
  | digits1 b p => cases b <;> rfl
  | ending b p => cases b <;> rfl
  | done b => cases b <;> rfl
  | _ => rfl

/-- PROBE source names determine the full semantic state, including borrow and prefix. -/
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
  | start p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.start (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.digits0 (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits1 b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | ending b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | done b =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact congrArg State.done (bool_sep h).1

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

/-- Reset-start key equality separates its semantic key from the following field. -/
theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') :
    k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | continueKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | terminalKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflectNorth
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep bool_sep dir_inj)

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

end Tile.Construction.Prefix.ProbeTailSpellReflectNorth



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflect
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflect

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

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
  | resetStart p key => rfl

/-- The full PROBE character grammar is injective, without a stock-membership premise. -/
theorem labelChars_inj (l l' : Label) (h : labelChars l = labelChars l') : l = l' := by
  have hk := congrArg labelKey h
  rw [labelKey_eq, labelKey_eq] at hk
  cases l with
  | north g =>
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | guide p s port =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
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

/-- Equal source String spellings force equal typed PROBE labels. This discharges
query-local spelling reflection for every label, including all station open faces. -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList,
    String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Prefix.ProbeTailSpellReflect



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

-- source: Tile.Construction.Probe.TailRouteReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

/-- **Normal form of a serial tile**: output first, then input, nothing else. -/
theorem serial_eq (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i = fun e =>
      if e = outFace ph i then some (outPort q ph i)
      else if e = inFace ph i then some (inPort q ph i) else none := by
  funext e
  unfold serialTile outFace outPort inFace inPort prevPt
  by_cases h : i.val + 1 < (points ph).length <;> simp [h]

/-- A face differs from its opposite. -/
theorem ne_opposite (e : Direction 3) : e ≠ e.opposite := by
  intro h
  have := congrArg Direction.sign h
  cases hs : e.sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

/-- No serial tile has its input and output on one face (closed check per phase). -/
theorem in_ne_out (ph : Phase) : ∀ i, inFace ph i ≠ outFace ph i := by
  cases ph <;> decide

/-- A serial tile carries its input port on its input face. -/
theorem serial_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (inFace ph i) = some (inPort q ph i) := by
  rw [serial_eq]
  simp [in_ne_out ph i]

variable (S : System 3 Port) (hstock : S.tileSet = stockT) (hstr : ∀ l, 0 < S.glue.strength l)

include hstock hstr

end Tile.Construction.Probe.TailRouteReset



end

-- source: Tile.Construction.Probe.TailSpellReflectReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSpellReflectReset

open Tile.Construction.Prefix.ProbeResetLN

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

theorem phaseSpell_eq (p : Bool) (ph : Phase) :
    phaseStem p ph = String.ofList (phaseChars p ph) := by
  cases ph <;> dsimp only [phaseStem, phaseChars] <;>
    repeat rewrite [String.ofList_append]
  all_goals rewrite [paritySpell_eq]; rfl

/-- The character grammar is exactly the existing source String spelling. -/
theorem spell_eq (l : Port) : spell l = String.ofList (portChars l) := by
  cases l with
  | edge p ph i =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [phaseSpell_eq, toString_eq]
      rfl
  | launch p =>
      dsimp only [spell, portChars]
      exact labelSpell_eq (.north (.lo (!p) .head 3))
  | lower p first =>
      cases first <;> dsimp only [spell, portChars] <;>
        repeat rewrite [String.ofList_append]
      all_goals
        rewrite [paritySpell_eq]
        simp only [String.append_assoc]
        rfl
  | r2 => rfl
  | _ =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [paritySpell_eq]
      rfl

theorem phaseKey_eq (p : Bool) (ph : Phase) (r : List Char) :
    phaseKey (phaseChars p ph ++ r) = phaseIdx ph := by
  cases ph <;> cases p <;> rfl

/-- A reset phase stem followed by a comma determines phase, parity and remainder. -/
theorem phase_sep {p p' : Bool} {ph ph' : Phase} {r r' : List Char}
    (h : phaseChars p ph ++ ',' :: r = phaseChars p' ph' ++ ',' :: r') :
    p = p' ∧ ph = ph' ∧ r = r' := by
  have hk := congrArg phaseKey h
  rw [phaseKey_eq, phaseKey_eq] at hk
  cases ph <;> cases ph' <;> simp [phaseIdx] at hk
  all_goals
    dsimp only [phaseChars] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨hp, h⟩ := parity_sep h
    exact ⟨hp, rfl, by simpa only [List.cons.injEq, true_and] using h⟩

theorem portKey_eq (l : Port) : portKey (portChars l) = portIdx l := by
  cases l with
  | continueIn p => cases p <;> rfl
  | terminalIn p => cases p <;> rfl
  | _ => rfl

/-- The reset character grammar is injective for every natural edge index. -/
theorem portChars_inj (l l' : Port) (h : portChars l = portChars l') : l = l' := by
  have hk := congrArg portKey h
  rw [portKey_eq, portKey_eq] at hk
  cases l with
  | edge p ph i =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' ph' i'
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      obtain ⟨hp, hph, h⟩ := phase_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      subst hp hph hi
      rfl
  | continueIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.continueIn (parity_sep h).1
  | terminalIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.terminalIn (parity_sep h).1
  | tailFork p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.tailFork (parity_sep h).1
  | lower p first =>
      cases l' <;> simp [portIdx] at hk
      rename_i p' first'
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      obtain ⟨hp, hrest⟩ := parity_sep h
      clear h
      subst hp
      have hf : first = first' := by
        cases first <;> cases first'
        · rfl
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · exact absurd (List.cons.inj hrest).1 (by decide)
        · rfl
      subst hf
      rfl
  | westIn p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.westIn (parity_sep h).1
  | arrive p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.arrive (parity_sep h).1
  | upper p =>
      cases l' <;> simp [portIdx] at hk
      ((
          
              (dsimp only [portChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append,
                 List.cons.injEq, true_and] at h)))
      exact congrArg Port.upper (parity_sep h).1
  | launch p =>
      cases l' <;> simp [portIdx] at hk
      rename_i p'
      change labelChars (.north (.lo (!p) .head 3)) =
        labelChars (.north (.lo (!p') .head 3)) at h
      have hl := Tile.Construction.Prefix.ProbeTailSpellReflect.labelChars_inj _ _ h
      have hp : Bool.not p = Bool.not p' := by
        injection hl with hport
        injection hport with hp
      have hp' : p = p' := by simpa using congrArg Bool.not hp
      exact congrArg Port.launch hp'
  | r2 =>
      cases l' <;> simp [portIdx] at hk
      rfl

/-- Equal reset source spellings determine exactly the same typed port. This
supplies queried-label reflection for every retained reset face. -/
theorem spell_injective : Function.Injective spell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [spell_eq l, spell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact portChars_inj l l' h2

end Tile.Construction.Probe.TailSpellReflectReset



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

-- source: Tile.Construction.Prefix.ProbeTailRouteProbeGeom
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt Tile.Construction.Probe.TailRouteReset

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

/-- **The next return tile receives on the opposite face.** -/
theorem ret_in_succ' (p w : Bool) :
    ∀ i, i < rlen p w - 1 → rin p w (i + 1) = (rout p w i).opposite := by
  cases p <;> cases w <;> decide

theorem ret_in_succ (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) :
    rin p w (i + 1) = (rout p w i).opposite :=
  ret_in_succ' p w i (by omega)

theorem rin_zero (p w : Bool) : rin p w 0 = xm := by
  cases p <;> cases w <;> decide

theorem rout_last (p w : Bool) : rout p w (rlen p w - 1) = xp := by
  cases p <;> cases w <;> decide

theorem guide_in_ne_out : ∀ i : Fin 63, gin i ≠ gout i := by decide

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem gin_zero : gin 0 = xm := by decide

theorem gout_last : gout 62 = xp := by decide

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom



end

-- source: Tile.Construction.Probe.ResetFaces
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Probe.TailRouteReset (outFace outPort inFace inPort serial_eq in_ne_out ne_opposite)

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

theorem final_send (q : Bool) (ph : Phase) : sendFace (finalPort q ph) = finalDirection ph := by
  cases ph <;> rfl

/-- **Every labelled face of a reset role is its input or its port's send face.** -/
theorem face_cases (r : Role) (f : Direction 3) (l : Port) (h : typedFaces r f = some l) :
    f = rIn r ∨ f = sendFace l := by
  cases r with
  | serial q ph i =>
      change serialTile q ph i f = some l at h
      rw [serial_eq] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · cases h
        right
        subst h1
        unfold outPort outFace
        by_cases hn : i.val + 1 < (points ph).length
        · simp only [hn, ↓reduceIte, ↓reduceDIte, sendFace]
        · simp only [hn, ↓reduceIte, ↓reduceDIte]
          exact (final_send q ph).symm
      · exact Or.inl h2
  | fork q first =>
      change forkTile q first f = some l at h
      by_cases h1 : f = xp
      · exact Or.inl h1
      · right
        by_cases h2 : f = zm
        · subst h2
          simp only [forkTile, show (zm : Direction 3) ≠ xp by decide, ↓reduceIte,
            Option.some.injEq] at h
          subst h
          rfl
        · by_cases h3 : f = zp
          · subst h3
            simp only [forkTile, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ zm by decide, ↓reduceIte, Option.some.injEq] at h
            subst h
            rfl
          · simp [forkTile, h1, h2, h3] at h
  | guard => cases h

/-- No input face carries the PROBE launch. -/
theorem in_ne_launch (r : Role) (q : Bool) : typedFaces r (rIn r) ≠ some (.launch q) := by
  cases r with
  | serial p ph i =>
      change serialTile p ph i (inFace ph i) ≠ _
      rw [Tile.Construction.Probe.TailRouteReset.serial_in]
      unfold inPort
      split_ifs
      · cases ph <;> simp [firstPort]
      · simp
  | fork p first =>
      change forkTile p first xp ≠ _
      cases first <;> simp [forkTile]
  | guard => simp [typedFaces]

/-- **Typed reset contact.** Two reset roles carrying one port on facing faces: the face is
the input of the first, or its opposite is the input of the second. -/
theorem typed_contact {r r' : Role} {e : Direction 3} {l : Port}
    (h1 : typedFaces r e = some l) (h2 : typedFaces r' e.opposite = some l) :
    e = rIn r ∨ e.opposite = rIn r' := by
  rcases face_cases r e l h1 with h | h
  · exact Or.inl h
  · rcases face_cases r' e.opposite l h2 with h' | h'
    · exact Or.inr h'
    · exact absurd (h.trans h'.symm) (ne_opposite e)

end Tile.Construction.Probe.ResetFaces



end

-- source: Tile.Construction.Probe.TailProbeUnionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnionGrammar

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeResetLN (Port)

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Probe.TailSpellReflectReset (portChars spell_eq)

open Tile.Construction.Family.OwnedSpellInjFields (nth)

theorem joint_probe (l : Label) : jointKey (labelChars l) = probeClass l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s g => cases g <;> rfl
  | resetStart p k => rfl

theorem joint_reset (r : Port) : jointKey (portChars r) = resetClass r := by
  cases r with
  | edge p ph i => cases ph <;> rfl
  | _ => rfl

/-- The continue input uses exactly the corresponding typed station reset-start spelling. -/
theorem continue_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn p) =
      labelSpell (.resetStart p .continueKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The terminal input uses exactly the corresponding typed station reset-start spelling. -/
theorem terminal_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.terminalIn p) =
      labelSpell (.resetStart p .terminalKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The head launch uses the opposite-parity station head spelling by definition. -/
theorem launch_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.launch p) =
      labelSpell (.north (.lo (!p) .head 3)) := rfl

/-- Every common spelling is one of the three intended aliases, with exact parameters. -/
theorem spell_eq_probe_cases (r : Port) (l : Label)
    (h : Tile.Construction.Prefix.ProbeResetLN.spell r = labelSpell l) :
    (∃ p, r = .continueIn p ∧ l = .resetStart p .continueKey) ∨
    (∃ p, r = .terminalIn p ∧ l = .resetStart p .terminalKey) ∨
    (∃ p, r = .launch p ∧ l = .north (.lo (!p) .head 3)) := by
  have hc := congrArg String.toList h
  rw [spell_eq, labelSpell_eq, String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg jointKey hc
  rw [joint_reset, joint_probe] at hk
  cases r with
  | continueIn p =>
      exact Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((continue_alias p).symm.trans h)).symm⟩
  | terminalIn p =>
      exact Or.inr (Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((terminal_alias p).symm.trans h)).symm⟩)
  | launch p =>
      exact Or.inr (Or.inr ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((launch_alias p).symm.trans h)).symm⟩)
  | _ => cases l <;> simp [resetClass, probeClass] at hk

end Tile.Construction.Probe.TailProbeUnionGrammar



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

-- source: Tile.Construction.Probe.TailRouteProbeDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

section Reader

variable (p : Parity) (s : State) (b : Bool)

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

theorem rface_ret (tr : Transition) (j : ℕ) :
    rface (.north (.returnPath tr j)) = rin tr.parity (wOf tr) j := rfl

theorem rface_bridge1 (tr : Transition) (o : Bool) : rface (.north (.bridge tr 1 o)) = yp := rfl

theorem rface_lo0 (p : Parity) (q : State) : rface (.north (.lo p q 0)) = xm := rfl

theorem rcv_ret (tr : Transition) (j : ℕ) (h : j < rlen tr.parity (wOf tr)) :
    rcv (.north (.returnPath tr j)) = some (retNF tr j) := by
  simp [rcv, h]

end Return

theorem guide_eq (p : Parity) (n : State) (i : Fin 63) :
    guideTile p n i = tile2 (gin i) (.guide p n (incoming i)) (gout i) (.guide p n (outgoing i)) :=
  rfl

section Station

variable (p : Parity) (s : State) (b : Bool)

end Station

end Tile.Construction.Probe.TailRouteProbeDecoder



end

-- source: Tile.Construction.Probe.StationFaces
section

set_option autoImplicit false

namespace Tile.Construction.Probe.StationFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem D_some {f : Direction 3} {l : Label} {x : T3} (h : D f l = some x) :
    rface l = f ∧ rcv l = some x := by
  unfold D at h
  split_ifs at h with hf
  · exact ⟨hf.symm, h⟩

theorem rs_not_decoded {f : Direction 3} {l : Label} {x : T3} (hr : IsRS l)
    (h : D f l = some x) : False := by
  cases l with
  | resetStart p k => simp [D, rcv] at h
  | north _ => exact hr
  | guide _ _ _ => exact hr

theorem spec2_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : Out d₂ g₂) : Spec2 (tile2 d₁ g₁ d₂ g₂) := by
  refine ⟨d₁, ⟨g₁, by simp [tile2], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile2, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout
  · simp [h2] at h

theorem spec2_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂)
    (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : Out d₂ g₂) (hout3 : Out d₃ g₃) : Spec2 (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  refine ⟨d₁, ⟨g₁, by simp [tile3], by simp [D, hf, hin]⟩, ?_⟩
  intro f l h h1
  simp only [tile3, h1, ↓reduceIte] at h
  by_cases h2 : f = d₂
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    exact hout2
  · by_cases h3 : f = d₃
    · subst h3
      simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hout3
    · simp [h2, h3] at h

section Reader

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_lu : Spec2 (rawTile p s b .lu) := by
  show Spec2 (tile2 zm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_ln : Spec2 (rawTile p s b .ln) := by
  show Spec2 (tile2 xm _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_pb : Spec2 (rawTile p s b .pb) := by
  show Spec2 (tile2 xm _ zm _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bl : Spec2 (rawTile p s b .bl) := by
  show Spec2 (tile2 zp _ xp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_en : Spec2 (rawTile p s b .en) := by
  show Spec2 (tile3 xm _ ym _ yp _)
  exact spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inl ⟨id, rfl⟩)

theorem spec2_branch : Spec2 (rawTile p s b .branch) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_branchBack : Spec2 (rawTile p s b .branchBack) := by
  show Spec2 (tile2 xp _ (if b then yp else ym) _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, by cases b <;> rfl⟩)

theorem spec2_branchLow : Spec2 (rawTile p s b .branchLow) := by
  show Spec2 (tile2 (if b then ym else yp) _ xm _)
  exact spec2_tile2 (by cases b <;> decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec2 x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec2_lu p s b
  · exact spec2_ln p s b
  · exact spec2_pb p s b
  · exact spec2_bl p s b
  · exact spec2_en p s b
  · exact spec2_branch p s b
  · exact spec2_branchBack p s b
  · exact spec2_branchLow p s b

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_start : Spec2 (startTile p s b) := by
  cases p
  · show Spec2 (tile2 xp _ zp _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · show Spec2 (tile2 xp _ xm _)
    exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_startSecond : Spec2 (startSecondTile p s b) := by
  show Spec2 (tile2 xp _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_bridgeStart : Spec2 (bridgeStartTile p s b) := by
  show Spec2 (tile2 zm _ zp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_corner : Spec2 (northCornerTile p s b) := by
  show Spec2 (tile2 zm _ yp _)
  exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_run (i : ℕ) (hi : i < kOf (transition p s b)) :
    Spec2 (runNF (transition p s b) i) := by
  unfold runNF
  refine spec2_tile2 (by decide) ?_ rfl ?_
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs
    · exact Or.inl ⟨id, rfl⟩
    · exact Or.inl ⟨id, rfl⟩

theorem spec2_bridge0 : Spec2 (bridge0NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

theorem spec2_term : Spec2 (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
  · exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec2 (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec2_tile2 hio ?_ rfl ?_
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_bridge1, h1, rout_cDown]
      rfl
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ i h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      rfl

theorem spec2_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec2 (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec2_tile2 hio ?_ ?_ ?_
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · refine Or.inl ⟨id, ?_⟩
      rw [rface_ret]
      exact ret_in_succ p _ _ h2
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec2_bridge1 : Spec2 (bridge1NF (transition p s b)) :=
  spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)

end Return

theorem spec2_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec2 (loNF p q k) := by
  unfold loNF
  refine spec2_tile2 (by decide) ?_ ?_ ?_
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · exact Or.inl ⟨id, rfl⟩
    · refine Or.inl ⟨id, ?_⟩
      simp only [rface]
      have h3 : ¬ (k + 1 = 3) := fun h3 => h (Or.inl (by omega))
      rw [if_neg h3]
      rfl

theorem spec2_guide (p : Parity) (n : State) (i : Fin 63) : Spec2 (guideTile p n i) := by
  rw [guide_eq]
  refine spec2_tile2 (guide_in_ne_out i) ?_ ?_ ?_
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · refine Or.inl ⟨?_, ?_⟩
    · unfold outgoing
      split_ifs <;> exact id
    · by_cases hl : i.val + 1 < 63
      · simp only [outgoing, hl, ↓reduceDIte, rface]
        exact guide_in_succ i hl
      · have : i = 62 := Fin.ext (by have := i.isLt; omega)
        subst this
        show xm = (gout 62).opposite
        rw [gout_last]
        rfl

theorem spec2_fork (p : Parity) (n : State) : Spec2 (forkT p n) :=
  spec2_tile3 (by decide) (by decide) rfl rfl (Or.inl ⟨id, rfl⟩) (Or.inr ⟨trivial, rfl⟩)

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem spec2_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec2 (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner false s b
    · rw [run_eq]
      exact spec2_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec2_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec2_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec2_corner true s b
    · rw [run_eq]
      exact spec2_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec2_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl (Or.inl ⟨id, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec2_tile2 (by decide) rfl rfl
        (Or.inl ⟨id, by rw [rface_ret, rin_zero]; rfl⟩)

theorem spec2_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) :
    Spec2 x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec2_bridge0 p s b
  · exact spec2_raw_store p s b q0 t hm

theorem spec2_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec2 x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec2_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec2_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec2_ret_in p s b (by omega)
    · exact spec2_ret p s b i.val hlt hci

theorem spec2_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec2 x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec2_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec2_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec2_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station has one decoded input and outputs elsewhere.** -/
theorem spec2_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec2 x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec2_reader p s b q x h
  · exact spec2_store p s b q x h
  · exact spec2_return p s b q x h
  · exact spec2_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec2_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec2_fork p (step s b).2

end Station

theorem spec2 (x : T3) (hx : x ∈ TS) : Spec2 x := by
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec2_station p s b q x hm

/-- Inside `Spec2`, the decoder returns the tile only on the designated face. -/
theorem spec2_decoded {x : T3} {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    {f : Direction 3} {l : Label} (hf : x f = some l) (hd : D f l = some x) : f = fin := by
  by_contra hne
  rcases hout f l hf hne with ⟨_, hr⟩ | ⟨hrs, _⟩
  · exact ne_opposite f ((D_some hd).1.symm.trans hr)
  · exact rs_not_decoded hrs hd

theorem inF_eq {x : T3} (hx : x ∈ TS) {fin : Direction 3}
    (hout : ∀ f l, x f = some l → f ≠ fin → Out f l)
    (hin : ∃ l, x fin = some l ∧ D fin l = some x) : inF x = fin := by
  have hex : ∃ f, ∃ l, x f = some l ∧ D f l = some x := ⟨fin, hin⟩
  unfold inF
  rw [dif_pos hex]
  obtain ⟨l, hl, hd⟩ := Classical.choose_spec hex
  exact spec2_decoded hout hl hd

/-- **Every labelled face is the input or an output.** -/
theorem face_cases {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l) :
    (f = inF x ∧ D f l = some x) ∨ (f ≠ inF x ∧ Out f l) := by
  obtain ⟨fin, hin, hout⟩ := spec2 x hx
  rw [inF_eq hx hout hin]
  by_cases h : f = fin
  · subst h
    obtain ⟨l', hl', hd⟩ := hin
    rw [hf] at hl'
    cases hl'
    exact Or.inl ⟨rfl, hd⟩
  · exact Or.inr ⟨h, hout f l hf h⟩

/-- A reset-start port of a station tile sits on `yp`, off the input. -/
theorem rs_face {x : T3} (hx : x ∈ TS) {f : Direction 3} {l : Label} (hf : x f = some l)
    (hrs : IsRS l) : f = yp := by
  rcases face_cases hx hf with ⟨_, hd⟩ | ⟨_, ⟨hn, _⟩ | ⟨_, h⟩⟩
  · exact (rs_not_decoded hrs hd).elim
  · exact (hn hrs).elim
  · exact h

/-- **Typed station contact.** Two station tiles carrying one label on facing faces: the face
is the input of the first, or its opposite is the input of the second. -/
theorem typed_contact {a a' : T3} (ha : a ∈ TS) (ha' : a' ∈ TS) {e : Direction 3} {l : Label}
    (h1 : a e = some l) (h2 : a' e.opposite = some l) :
    e = inF a ∨ e.opposite = inF a' := by
  rcases face_cases ha h1 with ⟨h, _⟩ | ⟨_, hout⟩
  · exact Or.inl h
  · rcases face_cases ha' h2 with ⟨h, _⟩ | ⟨_, hout'⟩
    · exact Or.inr h
    · exfalso
      rcases hout with ⟨hn, hr⟩ | ⟨hrs, hy⟩
      · rcases hout' with ⟨_, hr'⟩ | ⟨hrs', _⟩
        · rw [Direction.opposite_opposite] at hr'
          exact ne_opposite e (hr'.symm.trans hr)
        · exact hn hrs'
      · rcases hout' with ⟨hn', _⟩ | ⟨_, hy'⟩
        · exact hn' hrs
        · rw [hy] at hy'
          exact absurd hy' (by decide)

end Tile.Construction.Probe.StationFaces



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

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

/-- The seam fork of the lane of side `s` (installed in frame `s + 2`) sends `seamLabel s p`
across its output face, and the apex head of the same side and parity carries exactly that
label on the opposite face. Four sides × two parities, decided by the kernel. -/
theorem seamFork_bonds_apexHead (s : Fin 4) (p : Bool) :
    seamFork (s + 2) p (outputDir (s + 2)) = some (seamLabel s p) ∧
      apexHead s p (outputDir (s + 2)).opposite = some (seamLabel s p) := by
  fin_cases s <;> cases p <;> decide +kernel

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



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

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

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

/-- A side-tagged label is unframed. -/
theorem unframed_side (a : String) (j : Fin 4) :
    Unframed (a ++ ("#side" ++ toString j.val)) := by
  intro j'' hj'' ℓ h
  have h1 := penult_side a j
  rw [h, penult_label hj''] at h1
  exact absurd (Option.some.inj h1) (by decide)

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

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem turn_opp (j : Fin 4) (e : Direction 3) : turn j e.opposite = (turn j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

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

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

/-- Every RACE55 source label is side-tagged. -/
theorem race55_label (y : PhysicalTile 3 String) (hy : y ∈
    Tile.Construction.Race.Race55Source.stringFamily.stock)
    (d : Direction 3) (m : String) (hm : y d = some m) :
    ∃ (a : String) (j : Fin 4), m = a ++ ("#side" ++ toString j.val) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  change (Tile.Construction.Race.Race55Source.typedTile i d).map
      Tile.Construction.Race.Race55Source.spell = some m at hm
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨_, g.1, rfl⟩

/-- **Every label of the RACE55 source is side-tagged, hence unframed.** -/
theorem classShaped_race55 (Cls : String → Prop) :
    ClassShaped Tile.Construction.Race.Race55Source.stringFamily Cls := by
  intro y hy d m hm _
  obtain ⟨a, j, rfl⟩ := race55_label y hy d m hm
  exact unframed_side a j

/-- **The RACE55 source never carries a closed label**: its frame-zero fibre at a closed label
is empty (so is its installed fibre at a framed closed label, by `recv_frame`). -/
theorem race55_fibre_empty (d : Direction 3) (ℓ : String) (hℓ : Closed ℓ) :
    Tile.Construction.Race.Race55Source.stringFamily.fibre d (some ℓ) = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  obtain ⟨a, j, rfl⟩ := race55_label x hx d ℓ hd
  exact side_not_closed a j hℓ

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

theorem p5Cls_append (a b : String) (h : P5Cls a) : P5Cls (a ++ b) := h.append b

theorem hprobe_sub : ∀ h ∈ HProbe, h ∈ HP5 := fun _ hp => List.mem_append_left _ hp

/-- **The side-zero reset-terminal tag of the old forks is in the class.** -/
theorem sideZero_headIn (p : Bool) : P5Cls (sideZeroLabel p) :=
  (resetTerminal_headIn p).append _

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

theorem recv_eq_empty {k : Inv.Fam} {m : String} (h : Absent k m) (d : Direction 3) :
    Recv (Inv.family k) d m = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  exact h x hx d hd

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

/-- **The installed structural Q6E fibre** at a framed closed class label. -/
theorem recv_q6e (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.q6e j')) (turn j d0) (label j ℓ) =
      if j' = j then (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d0 (some ℓ)).image
                      (inst j)
      else ∅ :=
  recv_frame _ _ j' (q6e_stock j') P5Cls p5Cls_append (classShaped_q6e P5Cls) sideZero_headIn
    j ℓ hℓ hc d0

/-- **The installed RACE55 fibre** at a framed closed class label is empty. -/
theorem recv_race55 (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (d0 : Direction 3) :
    Recv (Inv.family (.race55 j')) (turn j d0) (label j ℓ) = ∅ := by
  rw [recv_frame _ _ j' (race55_stock j') P5Cls p5Cls_append (classShaped_race55 P5Cls)
    sideZero_headIn j ℓ hℓ hc d0, race55_fibre_empty d0 ℓ hℓ, Finset.image_empty]
  split_ifs <;> rfl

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

/-- PROBE's north LO source names begin with P, including both parities. -/
theorem probe_north_head (port : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Head (Tile.Construction.Prefix.ProbeReader.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete PROBE typed spelling grammar. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> ((
                                                                   (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))

theorem probe_reset_port_head (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Head (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | tailFork p => exact Or.inr ⟨p,rfl⟩
  | continueIn p =>
    cases p <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | terminalIn p =>
    cases p <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | edge p ph i =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
                    Tile.Construction.Prefix.ProbeResetLN.phaseStem] <;>
      ((
          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                             ← String.append_assoc, String.reduceAppend]
                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; ((
                                                                       (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))))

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

/-- Source grammar exclusion transfers to the actual installed F schema,
including arbitrary independent catalogue and query frames. The PROBE source
invariant is used solely to establish exact seam identity. -/
theorem installed_absent (H : List String)
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK H g.1)
    (hguide : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g →
        SourceOK HProbe g.1)
    (j k : Fin 4) (l : String) (hl : Tile.Construction.Prefix.EvenSourceLabels.Closed l)
        (hc : HeadIn H l) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k l) := by
  intro x hx d he
  change x ∈
      ((Inv.family (.f j)).map Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock at hx
  rw [Tile.Construction.Family.Family.stock_map] at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [family_fixed hguide j t ht] at he
  exact family_face_excludes H hs j k t ht d l hl hc he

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

/-- Every actual PROBE reset port is explicitly covered by the combined heads. -/
theorem reset_head (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    HeadIn heads (Tile.Construction.Prefix.ProbeResetLN.spell r) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn r)
    (fun p hp => List.mem_append_left _ hp)

/-- The same completed source invariant excludes every closed reset port,
including the private internal edges and the continue/launch boundary labels. -/
theorem reset_absent
    (hs : ∀ d g, Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g → SourceOK heads g.1)
    (j k : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeResetLN.spell r)) :=
  Tile.Construction.Family.ProbeTailFInstalledTransport.installed_absent heads hs (guide_source hs)
      j k _
    (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped r).2 (reset_head r)

end Tile.Construction.Family.ProbeTailFCombinedTransport



end

-- source: Tile.Construction.Orientation.RaceRet
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.RaceRet

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role nativeTile aIn sIn)

open Tile.Construction.Return.Generated (inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Race.Labels (raceTile theta)

open Tile.Construction.Return.RetContact (predOf)

open Tile.Construction.Return.RetLabels (stripped tag)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Return.RetContact.retCheck

theorem serial_apex (p : Bool) (k : Fin 55) : Serial (.apex p k) := fun _ h => by cases h

end Tile.Construction.Orientation.RaceRet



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

-- source: Tile.Construction.Family.FProbeSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Family.ProbeTailFCombinedTransport (heads)

/-- No installed F frame presents a framed PROBE label. -/
theorem probe_absent (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
          l)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent f_source_ok j k l

/-- No installed F frame presents a framed PROBE reset port. -/
theorem reset_absent (j k : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeResetLN.spell r)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.reset_absent f_source_ok j k r

end Tile.Construction.Family.FProbe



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

-- source: Tile.Construction.Probe.ForwardChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeReader (Label physicalSpell labelSpell)

open Tile.Construction.Probe.StationChain (FLink NonTerm)

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.Construction.Probe.StationChain

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints evenReturnPoints oddReturnPoints)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece thisPoint incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece fork_guide_bond)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The source repair preserves every typed shared face other than its terminal reset port. -/
theorem repaired_nonterm_face (t : PhysicalTile 3 Label) (e : Direction 3) (l : Label)
    (hl : t e = some l) (hnt : NonTerm l) :
    Tile.Construction.FrameZero.Probe.repair (physicalSpell t) e = some (labelSpell l) := by
  have hs : physicalSpell t e = some (labelSpell l) := by
    simp only [physicalSpell, hl, Option.map_some]
  by_cases he : e = Tile.Checker.TreeStock.yp
  · subst e
    have hf : Tile.Construction.Prefix.InventoryRepair.terminalFork (physicalSpell t) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨-, p, hp⟩ :=
        Tile.Construction.FrameZero.ProbeSemantics.terminalFork_physicalSpell_iff t |>.mp h
      exact hnt p (Option.some.inj (hl.symm.trans hp))
    simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte] using
        hs
  · unfold Tile.Construction.FrameZero.Probe.repair
    split_ifs
    · simpa only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, if_neg he] using hs
    · exact hs

end

end Tile.Construction.Probe.ForwardChain



end

-- source: Tile.Construction.Probe.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Receivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv inst Absent Owner recv_z10b recv_q6e recv_race55 recv_eq_empty)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn Recv turn_opp)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls p5Cls_append)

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

theorem reset_base {y : PhysicalTile 3 String} (hy : y ∈
    Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mpr
  right; right
  apply (Tile.Construction.FrameZero.Core.mem_core_stock y).mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy))))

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

theorem faces_mem_reset {r : Tile.Construction.Prefix.ProbeResetLN.Role}
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    Tile.Construction.Prefix.ProbeResetLN.faces r ∈
        Tile.Construction.FrameZero.Probe.resetFamily.stock :=
  (Tile.Construction.FrameZero.Probe.mem_reset_stock _).mpr ⟨r, hk, rfl⟩

theorem rtile_mem_U5 (j : Fin 4) {r : Tile.Construction.Prefix.ProbeResetLN.Role}
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    rtile j r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  base_inst_mem_U5 j (reset_base (faces_mem_reset hk))

/-- Every typed PROBE spelling is closed. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) :=
  (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2

/-- A seam repair preserves every blank face. -/
theorem seamRepair_none (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t e = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t e = none := by
  have fork_none (p : Bool)
      (h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p e = none) :
      Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p e = none := by
    have he : e ≠ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j := by
      intro heq
      rw [heq, Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output] at h
      cases h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p e he]
    exact h
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs with htrue hfalse
  · exact fork_none true (by simpa only [htrue] using ht)
  · exact fork_none false (by simpa only [hfalse] using ht)
  · exact ht

theorem seamRepairAll_none (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t e = none :=
  seamRepair_none 0 _ e (seamRepair_none 1 _ e (seamRepair_none 3 t e ht))

/-- A blank frame-zero face remains blank in the installed frame. -/
theorem inst_none (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : inst j t (turn j e) = none := by
  apply seamRepairAll_none
  rw [Tile.Construction.FrameZero.ProbeTailOwnFibre.tile_turn, ht]
  rfl

/-- A typed station face other than the terminal reset port keeps its framed closed spelling. -/
theorem stile_face (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (h : a d = some l) (hnt : NonTerm l) :
    stile j a (turn j d) = some (Tile.Construction.Frames.Frozen.label j (labelSpell l)) :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face j _ d _ (probe_closed l)
    (Tile.Construction.Probe.ForwardChain.repaired_nonterm_face a d l h hnt)

theorem repair_none (t : PhysicalTile 3 String) (d : Direction 3) (h : t d = none) :
    Tile.Construction.FrameZero.Probe.repair t d = none := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork
    split_ifs with hd
    · subst hd; rw [h]; rfl
    · exact h
  · exact h

/-- A blank typed station face stays blank. -/
theorem stile_none (j : Fin 4) (a : PhysicalTile 3 Label) (d : Direction 3) (h : a d = none) :
    stile j a (turn j d) = none :=
  inst_none j _ d
    (repair_none _ d (by simp only [physicalSpell, h, Option.map_none]))

theorem reset_closed (g : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Closed (Tile.Construction.Prefix.ProbeResetLN.spell g) :=
  (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped g).2

/-- A typed reset face keeps its framed closed spelling. -/
theorem rtile_face (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) (d : Direction 3)
    (g : Tile.Construction.Prefix.ProbeResetLN.Port) (h :
        Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = some g) :
    rtile j r (turn j d) = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g)) :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face j _ d _ (reset_closed g)
    (by simp only [Tile.Construction.Prefix.ProbeResetLN.faces, h, Option.map_some])

/-- A blank typed reset face stays blank. -/
theorem rtile_none (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role) (d : Direction 3)
    (h : Tile.Construction.Prefix.ProbeResetLN.typedFaces r d = none) : rtile j r (turn j d) =
        none :=
  inst_none j _ d
    (by simp only [Tile.Construction.Prefix.ProbeResetLN.faces, h, Option.map_none])

set_option linter.constructorNameAsVariable false in
/-- **U5 receivers of a framed closed class label.** -/
theorem U5_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ)) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  obtain ⟨k, hk⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  have hD : D = turn j ((turn j).symm D) := (Equiv.apply_symm_apply _ _).symm
  have hrecv : x ∈ Recv (Inv.family k) (turn j ((turn j).symm D))
      (Tile.Construction.Frames.Frozen.label j ℓ) := by
    rw [← hD]
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨hk, hxD⟩
  by_cases ho : Owner k
  · cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.base_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inl hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hrecv
      split_ifs at hrecv with hjj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hrecv
        refine ⟨y, rfl, (Tile.Construction.Family.Family.mem_fibre.mp hy).2, ?_⟩
        rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem _ ℓ hc y hy with
            h | h | ⟨-, hd, hl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hd, Or.inr hl⟩)
      · exact absurd hrecv (Finset.notMem_empty _)
    | race55 j' =>
      rw [recv_race55 j' j ℓ hℓ hc] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | f j' =>
      rw [recv_eq_empty (hf j')] at hrecv
      exact absurd hrecv (Finset.notMem_empty _)
    | _ => exact (ho : False).elim
  · exact absurd hxD (Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k ho _
      (p5Cls_append _ _ hc) x hk D)

/-- **Whole-U* receivers of a framed closed class label**, given one U5 producer. -/
theorem star_recv (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hf : ∀ j', Absent (.f j') (Tile.Construction.Frames.Frozen.label j ℓ))
        (hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head ℓ)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j ℓ))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j ℓ)) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some ℓ ∧ ProbeAlt y ((turn j).symm D) ℓ := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · exact U5_recv j ℓ hℓ hc hf D x hold hxD
  · exact absurd hxD (Tile.Construction.Prefix.WorkingResetContact.N_no_head hH j y0 hy0 dy hy0l x
      hnew D)

theorem closed_ne_side0 {ℓ : String} (hℓ : Closed ℓ) (m : String) : ℓ ≠ m ++ "#side0" := by
  intro h
  have h1 : (m ++ "#side0").toList.getLast? = some ']' := h ▸ hℓ
  have h2 : Tile.Construction.Family.ProbeTailOwnStrings.lastChar (m ++ "#side0") = some '0' := by
    rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; rfl
  exact absurd (h1.symm.trans h2) (by decide)

theorem label_ne_side0 (l : Label) (m : String) : labelSpell l ≠ m ++ "#side0" :=
  closed_ne_side0 (probe_closed l) m

theorem spell_ne_side0 (g : Tile.Construction.Prefix.ProbeResetLN.Port) (m : String) :
    Tile.Construction.Prefix.ProbeResetLN.spell g ≠ m ++ "#side0" :=
  closed_ne_side0 (reset_closed g) m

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

/-- A repaired station face carrying a closed spelling is the plain spelling of the typed face. -/
theorem repair_closed_face (a : PhysicalTile 3 Label) (d : Direction 3) (m : String)
    (hm : ∀ m0, m ≠ m0 ++ "#side0")
    (h : Tile.Construction.FrameZero.Probe.repair (physicalSpell a) d = some m) :
    ∃ l, a d = some l ∧ labelSpell l = m := by
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨m0, -, rfl⟩
  · exact Option.map_eq_some_iff.mp h'
  · exact absurd rfl (hm m0)

/-- **Station pullback at a typed PROBE label.** -/
theorem station_pull {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) {d : Direction 3} {l : Label}
    (hd : y d = some (labelSpell l)) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∧ a d = some l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l', hl', he⟩ := repair_closed_face a d _ (label_ne_side0 l) hd
  have := Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective he
  subst this
  exact ⟨a, ha, rfl, hl'⟩

/-- **Station pullback at a reset port spelling.** -/
theorem station_pull_port {y : PhysicalTile 3 String}
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) {d : Direction 3}
    {g : Tile.Construction.Prefix.ProbeResetLN.Port} (hd : y d =
        some (Tile.Construction.Prefix.ProbeResetLN.spell g)) :
    ∃ a ∈ TS, y = Tile.Construction.FrameZero.Probe.repair (physicalSpell a) ∧
      ∃ l, a d = some l ∧ Tile.Construction.Prefix.ProbeResetLN.spell g = labelSpell l := by
  obtain ⟨a, ha, rfl⟩ := station_typed hy
  obtain ⟨l, hl, he⟩ := repair_closed_face a d _ (spell_ne_side0 g) hd
  exact ⟨a, ha, rfl, l, hl, he.symm⟩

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

/-- **Whole-U* receivers of a framed typed PROBE label.** -/
theorem station_recv (j : Fin 4) (l : Label)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3) (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (labelSpell l)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j (labelSpell l))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (labelSpell l) ∧
      ProbeAlt y ((turn j).symm D) (labelSpell l) :=
  star_recv j _ (probe_closed l) (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun j' => Tile.Construction.Family.FProbe.probe_absent j' j l)
        (Tile.Construction.Passes.Delay.DepositPrefixForeign.probe_label_head l)
    y0 hy0 dy hy0l D x hx hxD

/-- **Whole-U* receivers of a framed PROBE reset port.** -/
theorem reset_recv (j : Fin 4) (g : Tile.Construction.Prefix.ProbeResetLN.Port)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g)))
    (D : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.ProbeResetLN.spell g))) :
    ∃ y, inst j y = x ∧ y ((turn j).symm D) = some (Tile.Construction.Prefix.ProbeResetLN.spell g) ∧
      ProbeAlt y ((turn j).symm D) (Tile.Construction.Prefix.ProbeResetLN.spell g) :=
  star_recv j _ (reset_closed g) (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_port_headIn g)
    (fun j' => Tile.Construction.Family.FProbe.reset_absent j' j g)
        (Tile.Construction.Passes.Delay.DepositPrefixForeign.probe_reset_port_head g)
    y0 hy0 dy hy0l D x hx hxD

end Tile.Construction.Probe.Receivers



end

-- source: Tile.Construction.Probe.Contact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Probe.Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Probe.TailOwnPlatform (inst)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn turn_opp)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS inF face_cases typed_contact rs_face IsRS Out)

open Tile.Construction.Probe.ResetFaces (rIn sendFace)

open Tile.Construction.Probe.Receivers (stile rtile ProbeAlt)

open Tile.Construction.Probe.StationChain (NonTerm)

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem symm_opp (j : Fin 4) (d : Direction 3) :
    (turn j).symm (turn j d).opposite = d.opposite := by
  rw [← turn_opp, Equiv.symm_apply_apply]

/-- A station face carrying a level-3 LO label is the input, or is `zp` (the fork's launch). -/
theorem lo3_cases {a : PhysicalTile 3 Label} (ha : a ∈ TS) {d : Direction 3} {p : Bool}
    {s : Tile.Construction.Prefix.ProbeState.State} (h : a d = some (.north (.lo p s 3))) :
    d = inF a ∨ d = zp := by
  rcases face_cases ha h with ⟨hd, _⟩ | ⟨_, ⟨_, hr⟩ | ⟨hrs, _⟩⟩
  · exact Or.inl hd
  · right
    have hz : (zm : Direction 3) = d.opposite := hr
    rw [← Direction.opposite_opposite d, ← hz]
    rfl
  · exact hrs.elim

theorem lo_ne_rs {p q : Bool} {s : Tile.Construction.Prefix.ProbeState.State}
    {k : Tile.Construction.Prefix.ProbeReader.ResetKey} :
    (Label.north (.lo p s 3)) ≠ .resetStart q k := fun h => by cases h

theorem ne_guard {r : Role} {d : Direction 3} {g : Port} (h : typedFaces r d = some g) :
    r ≠ .guard := by
  rintro rfl
  cases h

/-- A reset face carrying the launch is the input or `zp`. -/
theorem launch_cases (r : Role) {d : Direction 3} {q : Bool}
    (h : typedFaces r d = some (.launch q)) :
    d = zp := by
  rcases Tile.Construction.Probe.ResetFaces.face_cases r d _ h with hd | hd
  · rw [hd] at h
    exact absurd h (Tile.Construction.Probe.ResetFaces.in_ne_launch r q)
  · exact hd

/-- **Whole-U* outgoing law of every PROBE station role.** -/
theorem station_contact (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (stile j a) u e) :
    e = turn j (inF a) ∨ StationChild j u e.opposite ∨ ResetChild j u e.opposite ∨
      TerminalPort j a e := by
  obtain ⟨g, hxg, hug⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn j d := ⟨(turn j).symm e, by simp⟩
  cases had : a d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.stile_none j a d had] at hxg
      cases hxg
  | some l =>
    by_cases hnt : NonTerm l
    · have hxl := Tile.Construction.Probe.Receivers.stile_face j a d l had hnt
      rw [hxl] at hxg
      cases hxg
      obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.station_recv j l (stile j a)
        (Tile.Construction.Probe.Receivers.stile_mem_U5 j ha) _ hxl _ u hu hug
      rw [symm_opp] at hy halt
      rcases halt with hs | hr | ⟨hz, hlau⟩
      · obtain ⟨a', ha', rfl, had'⟩ := Tile.Construction.Probe.Receivers.station_pull hs hy
        rcases typed_contact ha ha' had had' with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inl ⟨a', ha', rfl, by rw [← h, turn_opp]⟩)
      · obtain ⟨r, hk, rfl, g, hg, hsp⟩ := Tile.Construction.Probe.Receivers.reset_pull hr hy
        rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g l hsp with
          ⟨q, rfl, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, rfl, rfl⟩
        · have hdy : d = yp := rs_face ha had trivial
          rcases Tile.Construction.Probe.ResetFaces.face_cases r _ _ hg with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨r, hk, ne_guard hg, rfl, by rw [← h, turn_opp]⟩))
          · exfalso
            change d.opposite = yp at h
            rw [hdy] at h
            exact absurd h (by decide)
        · exact absurd rfl (hnt q)
        · have hdz : d.opposite = zp := launch_cases r hg
          have hd : d = zm := by
            rw [← Direction.opposite_opposite d, hdz]; rfl
          rcases lo3_cases ha had with h | h
          · exact Or.inl (by rw [h])
          · rw [hd] at h; exact absurd h (by decide)
      · obtain ⟨p, rfl⟩ : ∃ p, l = .north (.lo p .head 3) := by
          rcases hlau with h | h
          · exact ⟨false, Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective h⟩
          · exact ⟨true, Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective h⟩
        have hd : d = zm := by
          rw [← Direction.opposite_opposite d, hz]; rfl
        rcases lo3_cases ha had with h | h
        · exact Or.inl (by rw [h])
        · rw [hd] at h; exact absurd h (by decide)
    · have hex : ∃ p, l = .resetStart p .terminalKey := by
        by_contra hn
        push_neg at hn
        exact hnt (fun q h => hn q h)
      obtain ⟨p, rfl⟩ := hex
      have hdy : d = yp := rs_face ha had trivial
      subst hdy
      exact Or.inr (Or.inr (Or.inr ⟨p, had, rfl⟩))

/-- **Whole-U* outgoing law of every retained PROBE reset role.** -/
theorem reset_contact (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r =
    true)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (rtile j r) u e) :
    e = turn j (rIn r) ∨ StationChild j u e.opposite ∨ ResetChild j u e.opposite := by
  obtain ⟨g0, hxg, hug⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn j d := ⟨(turn j).symm e, by simp⟩
  cases hgd : typedFaces r d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.rtile_none j r d hgd] at hxg
      cases hxg
  | some g =>
    have hxl := Tile.Construction.Probe.Receivers.rtile_face j r d g hgd
    rw [hxl] at hxg
    cases hxg
    obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.reset_recv j g (rtile j r)
      (Tile.Construction.Probe.Receivers.rtile_mem_U5 j hk) _ hxl _ u hu hug
    rw [symm_opp] at hy halt
    rcases halt with hs | hr | ⟨hz, hlau⟩
    · obtain ⟨a', ha', rfl, l, had', hsp⟩ := Tile.Construction.Probe.Receivers.station_pull_port hs
        hy
      rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g l hsp with
        ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · have hdy : d.opposite = yp := rs_face ha' had' trivial
        rcases Tile.Construction.Probe.ResetFaces.face_cases r _ _ hgd with h | h
        · exact Or.inl (by rw [h])
        · exfalso
          change d = yp at h
          rw [h] at hdy
          exact absurd hdy (by decide)
      · have hdy : d.opposite = yp := rs_face ha' had' trivial
        rcases Tile.Construction.Probe.ResetFaces.face_cases r _ _ hgd with h | h
        · exact Or.inl (by rw [h])
        · exfalso
          change d = yp at h
          rw [h] at hdy
          exact absurd hdy (by decide)
      · have hdz : d = zp := launch_cases r hgd
        rcases lo3_cases ha' had' with h | h
        · exact Or.inr (Or.inl ⟨a', ha', rfl, by rw [← h, turn_opp]⟩)
        · rw [hdz] at h; exact absurd h (by decide)
    · obtain ⟨r', hk', rfl, g', hg', hsp⟩ := Tile.Construction.Probe.Receivers.reset_pull hr hy
      have hgg := Tile.Construction.Probe.TailSpellReflectReset.spell_injective hsp
      subst hgg
      rcases Tile.Construction.Probe.ResetFaces.typed_contact hgd hg' with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inr ⟨r', hk', ne_guard hg', rfl, by rw [← h, turn_opp]⟩)
    · have hd : d = zm := by
        rw [← Direction.opposite_opposite d, hz]; rfl
      have hg : ∃ q, g = .launch q := by
        obtain ⟨p, h⟩ : ∃ p, Tile.Construction.Prefix.ProbeResetLN.spell g =
            labelSpell (.north (.lo p .head 3)) := by
          rcases hlau with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g _ h with
          ⟨q, -, hl⟩ | ⟨q, -, hl⟩ | ⟨q, hq, -⟩
        · exact absurd hl lo_ne_rs
        · exact absurd hl lo_ne_rs
        · exact ⟨q, hq⟩
      obtain ⟨q, rfl⟩ := hg
      exact absurd ((launch_cases r hgd).symm.trans hd) (by decide)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (spellTile TW sealInF sealOuts)

open Tile.Construction.Prefix.SealReceivers (frameRole cr ChainChild)

open Tile.Construction.Family.OwnedFrame (turnJ)

end Tile.Construction.Probe.Contact



end

-- source: Tile.Construction.Orientation.Probe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell)

open Tile.Construction.Probe.StationFaces (TS inF)

open Tile.Construction.Probe.ResetFaces (rIn)

open Tile.Construction.Probe.Receivers (stile rtile)

open Tile.Construction.Probe.Contact (StationChild ResetChild TerminalPort)

open Tile.Construction.Prefix.ProbeResetLN (Role)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem station_child {j : Fin 4} {u : PhysicalTile 3 String} {d : Direction 3}
    (h : StationChild j u d) : ∃ s' : Src, tileRaw s' = u ∧ d = input s' := by
  obtain ⟨a, ha, rfl, hd⟩ := h
  exact ⟨.station j a ha, rfl, hd.symm⟩

theorem reset_child {j : Fin 4} {u : PhysicalTile 3 String} {d : Direction 3}
    (h : ResetChild j u d) : ∃ s' : Src, tileRaw s' = u ∧ d = input s' := by
  obtain ⟨r, hk, hg, rfl, hd⟩ := h
  exact ⟨.reset j r hk hg, rfl, hd.symm⟩

/-- **Reset sources**: the cone clause, children in this block. -/
theorem reset_case (j : Fin 4) (r : Role) (hk : Tile.Construction.FrameZero.Probe.keepReset r =
    true)
    (hg : r ≠ .guard) : Case (.reset j r hk hg) := by
  intro u e hu hpos
  rcases Tile.Construction.Probe.Contact.reset_contact j r hk u e hu hpos with h | h | h
  · exact Or.inl h
  · exact Or.inr (station_child h)
  · exact Or.inr (reset_child h)

/-- **Station sources**: the cone clause, or the contact is across the terminal reset port of
the final decision fork (the RACE55 handoff). -/
theorem station_case (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.station j a ha)) u e) :
    (e = input (.station j a ha) ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      TerminalPort j a e := by
  rcases Tile.Construction.Probe.Contact.station_contact j ha u e hu hpos with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (station_child h))
  · exact Or.inl (Or.inr (reset_child h))
  · exact Or.inr h

end Tile.Construction.Orientation.Probe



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

theorem apex_input (j : Fin 4) :
    (turn j yp).opposite =
      Tile.Construction.Race.Labels.theta 2 (j + 2) (Tile.Construction.Orientation.RaceRet.din
          (.apex false 0)) := by
  revert j
  decide

theorem apex_input' (j : Fin 4) (q : Bool) :
    (turn j yp).opposite =
      Tile.Construction.Race.Labels.theta 2 (j + 2) (Tile.Construction.Orientation.RaceRet.din
          (.apex q 0)) :=
  apex_input j

/-- **Station sources, full law**: every positive contact of a PROBE station source with a U*
tile is on its input, or the partner is a PROBE source whose input is the opposite face, or the
partner is the RACE55 apex source (of `Tile.Construction.Orientation.RaceRet`) whose input is the
opposite face (the terminal port). -/
theorem station_case_full (j : Fin 4) (a : PhysicalTile 3 Label) (ha : a ∈ TS)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Orientation.Probe.tileRaw (.station j a ha)) u e) :
    e = Tile.Construction.Orientation.Probe.input (.station j a ha) ∨
      (∃ s' : Tile.Construction.Orientation.Probe.Src, Tile.Construction.Orientation.Probe.tileRaw
          s' = u ∧
        e.opposite = Tile.Construction.Orientation.Probe.input s') ∨
      ∃ s' : Tile.Construction.Orientation.RaceRet.Src,
          Tile.Construction.Orientation.RaceRet.tileRaw s' = u ∧
        e.opposite = Tile.Construction.Orientation.RaceRet.input s' := by
  rcases Tile.Construction.Orientation.Probe.station_case j a ha u e hu hpos with h | ⟨q, hq, rfl⟩
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right
    right
    obtain ⟨g, hxg, hug⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    have hs : stile j a (outputDir j) = some (seamLabel (j + 2) q) := by
      rw [terminal_stile j ha hq]
      exact seamFork_output j q
    have hg : g = seamLabel (j + 2) q := Option.some.inj (hxg.symm.trans hs)
    subst hg
    have hu' := star_seam_receiver j ha hq hu hug
    subst hu'
    exact ⟨.race 2 (j + 2) (.apex q 0) (Tile.Construction.Orientation.RaceRet.serial_apex q 0) hu,
        rfl,
      apex_input' j q⟩

end Tile.Construction.Probe.Terminal



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every original PROBE station has its whole-U* child in this sum,
including the terminal fork's original RACE55 apex child. -/
theorem probeStation_case (j : Fin 4) (a : PhysicalTile 3
    Tile.Construction.Prefix.ProbeReader.Label)
    (ha : a ∈ Tile.Construction.Probe.StationFaces.TS) : SumCase (.probe (.station j a ha)) := by
  intro u e hu hpos
  rcases Tile.Construction.Probe.Terminal.station_case_full j a ha u e hu hpos with
    h | ⟨s,ht,hi⟩ | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩
  · exact Or.inr ⟨.raceRet s,ht,hi⟩

/-- Every retained non-guard PROBE reset source has its child in this sum. -/
theorem probeReset_case (j : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Role)
    (hk : Tile.Construction.FrameZero.Probe.keepReset r = true) (hg : r ≠ .guard) :
    SumCase (.probe (.reset j r hk hg)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Probe.reset_case j r hk hg u e hu hpos with h | ⟨s,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.probe s,ht,hi⟩

end Tile.Construction.Orientation.OrientationCertificate



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem lift {s : Tile.Construction.Orientation.OrientationCertificate.Src}
    (h : Tile.Construction.Orientation.OrientationCertificate.SumCase s) : SumCase (.base s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩

theorem probe_case_proof : ∀ s : Tile.Construction.Orientation.Probe.Src, SumCase (.base (.probe s))
  | .station j a ha => lift (Tile.Construction.Orientation.OrientationCertificate.probeStation_case
      j a ha)
  | .reset j r hk hg => lift (Tile.Construction.Orientation.OrientationCertificate.probeReset_case j
      r hk hg)

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ s : Tile.Construction.Orientation.Probe.Src, SumCase (.base (.probe s)) :=
  @Tile.Construction.Orientation.Closure.probe_case_proof
end
