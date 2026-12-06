-- Prove2me | solution 1 for Tile.Construction.Reset.Registration.reset_source_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:02:23.86857+00:00
-- url     : https://prove2.me/submissions/e0a75320-fa58-4f51-9167-c7ccdd297a91

import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_d5.hex_92.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_reset_port_headIn
import Definitions.hex_1b.hex_8c.Def_Tile_Construction_Reset_Registration
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_1f.hex_fe.Thm_Tile_Construction_Reset_Registration_reset_next_not_Blk
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
import Definitions.hex_ad.hex_0e.Def_Tile_Construction_Chain_ProbeTailRouteCore
import Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
import Theorems.hex_66.hex_36.Thm_Tile_Construction_Family_ProbeTailFCombinedTransport_probe_absent
import Theorems.hex_74.hex_2e.Thm_Tile_Construction_Family_ProbeTailOwnForeign_foreign_absent
import Theorems.hex_c6.hex_f2.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_base_fibre_mem
import Theorems.hex_97.hex_62.Thm_Tile_Construction_Probe_TailOwnPlatform_recv_z10b
import Theorems.hex_25.hex_60.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_q6e_fibre_mem
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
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
import Mathlib.Computability.Primrec.List
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.List.Infix
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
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
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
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
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

end Tile.Construction.Probe.Word



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

end Driver

end Tile.Construction.Passes.Driver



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

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem nbr_xp (x y z : ℤ) : nbr (pos x y z) xp = pos (x + 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_xm (x y z : ℤ) : nbr (pos x y z) xm = pos (x - 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xm, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_yp (x y z : ℤ) : nbr (pos x y z) yp = pos x (y + 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, yp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_ym (x y z : ℤ) : nbr (pos x y z) ym = pos x (y - 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, ym, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_zp (x y z : ℤ) : nbr (pos x y z) zp = pos x y (z + 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zp, pos,
                              AxisSign.coefficient] <;> ring

theorem nbr_zm (x y z : ℤ) : nbr (pos x y z) zm = pos x y (z - 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zm, pos,
                              AxisSign.coefficient] <;> ring

/-- **The face toward the next point leads to the next cell.** -/
theorem toward_nbr (a b : Pt) (h : UnitStep a b) : nbr (cp a) (toward a b) = cp b := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]; exact nbr_xp x y z
  · rw [toward_mx]; exact nbr_xm x y z
  · rw [toward_py]; exact nbr_yp x y z
  · rw [toward_my]; exact nbr_ym x y z
  · rw [toward_pz]; exact nbr_zp x y z
  · rw [toward_mz]; exact nbr_zm x y z

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

/-- Neighbours commute with translations. -/
theorem nbr_translate (v q : Position 3) (e : Direction 3) :
    nbr (Position.translate v q) e = Position.translate v (nbr q e) := by
  simp only [nbr, Position.translate]
  funext i
  simp only [Pi.add_apply]
  ring

end Tile.Construction.Prefix.ProbeTailRoutePt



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

-- source: Tile.Construction.Prefix.ProbeResetLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeResetLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact image of all nonstation roles added by Probe private_inventory. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.ProbeResetLN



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

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆
    Tile.Construction.Prefix.ProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.Probe.TailRouteReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRoutePt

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

/-- A passed unit-step check, read at an index. -/
theorem unitChain_get : ∀ (l : List Pt), unitChain l = true →
    ∀ i (h : i + 1 < l.length), UnitStep (l[i]'(by omega)) l[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, hc, i, h => by
      simp only [unitChain, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases i with
      | zero => exact hc.1
      | succ i =>
          have := unitChain_get (b :: rest) hc.2 i (by simp at h ⊢; omega)
          simpa using this

/-- The source polyline of a phase steps by unit vectors, from its producer on. -/
theorem phaseGeom (ph : Phase) : unitChain (producer ph :: points ph) = true := by
  cases ph <;> decide

/-- Consecutive points of a phase are unit steps. -/
theorem unit_next (ph : Phase) (i : ℕ) (h : i + 1 < (points ph).length) :
    UnitStep ((points ph)[i]'(by omega)) ((points ph)[i + 1]) := by
  have := unitChain_get _ (phaseGeom ph) (i + 1) (by simp; omega)
  simpa using this

/-- Each point is a unit step from the point before it. -/
theorem unit_prev (ph : Phase) (i : Fin (points ph).length) :
    UnitStep (prevPt ph i) (points ph)[i.val] := by
  unfold prevPt
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have hlen := phase_length_pos ph
    have := unitChain_get _ (phaseGeom ph) 0 (by simp; omega)
    simpa [h0] using this
  · simp only [h0, ↓reduceDIte]
    have := unit_next ph (i.val - 1) (by omega)
    have he : i.val - 1 + 1 = i.val := by omega
    simp only [he] at this
    exact this

/-- The input face is the opposite of the previous output face. -/
theorem inFace_eq (ph : Phase) (i : Fin (points ph).length) (h : 0 < i.val) :
    inFace ph i = (toward ((points ph)[i.val - 1]'(by omega))
      (points ph)[i.val]).opposite := by
  have hu := unit_prev ph i
  unfold inFace
  unfold prevPt at hu ⊢
  simp only [show i.val ≠ 0 by omega, ↓reduceDIte] at hu ⊢
  exact toward_swap _ _ hu

/-- A face differs from its opposite. -/
theorem ne_opposite (e : Direction 3) : e ≠ e.opposite := by
  intro h
  have := congrArg Direction.sign h
  cases hs : e.sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

/-- No serial tile has its input and output on one face (closed check per phase). -/
theorem in_ne_out (ph : Phase) : ∀ i, inFace ph i ≠ outFace ph i := by
  cases ph <;> decide

theorem candR_inPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    candR (inPort q ph i) = some (serialTile q ph i) := by
  unfold inPort
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, phase_length_pos ph⟩ := Fin.ext h0
    subst hi
    cases ph <;> rfl
  · simp only [h0, ↓reduceIte, candR]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext (by simp; omega)

/-- A serial tile carries its input port on its input face. -/
theorem serial_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (inFace ph i) = some (inPort q ph i) := by
  rw [serial_eq]
  simp [in_ne_out ph i]

/-- A serial tile carries its output port on its output face. -/
theorem serial_out (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (outFace ph i) = some (outPort q ph i) := by
  rw [serial_eq]
  simp

/-- The decoder recognises every input face. -/
theorem DR_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    DR (inFace ph i) (inPort q ph i) = some (serialTile q ph i) := by
  unfold DR
  rw [candR_inPort]
  simp [serial_in]

/-- The decoder declines the final output of every phase. -/
theorem DR_final (q : Bool) (ph : Phase) : DR (finalDirection ph) (finalPort q ph) = none := by
  cases ph <;> cases q <;> decide

/-- The decoder declines every nonfinal output face. -/
theorem DR_out (q : Bool) (ph : Phase) (i : Fin (points ph).length)
    (h : i.val + 1 < (points ph).length) :
    DR (outFace ph i) (.edge q ph i.val) = none := by
  simp only [DR, candR, h, ↓reduceDIte]
  rw [if_neg]
  rw [serial_eq]
  have hin : inFace ph ⟨i.val + 1, h⟩ = (outFace ph i).opposite := by
    rw [inFace_eq ph ⟨i.val + 1, h⟩ (by simp)]
    unfold outFace
    simp [h]
  have hne : outFace ph i ≠ inFace ph ⟨i.val + 1, h⟩ := by
    rw [hin]
    exact ne_opposite _
  simp only [hne, ↓reduceIte]
  split_ifs
  · unfold outPort
    split_ifs
    · simp
    · cases ph <;> simp [finalPort]
  · simp

/-- **The reset decoder is consistent on the reset stock.** -/
theorem DR_ok : DecoderOK stockT DR := by
  intro x hx f l hf
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
  cases r with
  | serial q ph i =>
      change serialTile q ph i f = some l at hf
      rw [serial_eq] at hf
      dsimp only at hf
      split_ifs at hf with h1 h2
      · cases hf
        subst h1
        left
        unfold outPort
        by_cases hn : i.val + 1 < (points ph).length
        · simp only [hn, ↓reduceIte]
          exact DR_out q ph i hn
        · simp only [hn, ↓reduceIte]
          have hf : outFace ph i = finalDirection ph := by
            unfold outFace
            simp [hn]
          rw [hf]
          exact DR_final q ph
      · cases hf
        subst h2
        right
        exact DR_in q ph i
  | fork q first =>
      change forkTile q first f = some l at hf
      cases q <;> cases first <;> revert f l hf <;> decide
  | guard =>
      change (none : Option Port) = some l at hf
      cases hf

/-- The nonfinal out-face is the face toward the next point. -/
theorem outFace_next (ph : Phase) (i : Fin (points ph).length)
    (h : i.val + 1 < (points ph).length) :
    outFace ph i = toward (points ph)[i.val] (points ph)[i.val + 1] := by
  unfold outFace
  simp [h]

theorem outFace_last (ph : Phase) (i : Fin (points ph).length)
    (h : ¬ i.val + 1 < (points ph).length) :
    outFace ph i = finalDirection ph := by
  unfold outFace
  simp [h]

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

-- source: Tile.Construction.Probe.TailRouteProbeDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem spec_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : rface g₂ ≠ d₂ ∨ rcv g₂ = none) : Spec (tile2 d₁ g₁ d₂ g₂) := by
  intro f l h
  simp only [tile2] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · simp [h1, h2] at h

theorem spec_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : rface g₂ ≠ d₂ ∨ rcv g₂ = none) (hout3 : rface g₃ ≠ d₃ ∨ rcv g₃ = none) :
    Spec (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro f l h
  simp only [tile3] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout2 with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · by_cases h3 : f = d₃
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        left
        rcases hout3 with h | h
        · simp [D, Ne.symm h]
        · simp [D, h]
      · simp [h1, h2, h3] at h

section Reader

variable (p : Parity) (s : State) (b : Bool)

theorem spec_lu : Spec (rawTile p s b .lu) := by
  show Spec (tile2 zm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_ln : Spec (rawTile p s b .ln) := by
  show Spec (tile2 xm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_pb : Spec (rawTile p s b .pb) := by
  show Spec (tile2 xm _ zm _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bl : Spec (rawTile p s b .bl) := by
  show Spec (tile2 zp _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_en : Spec (rawTile p s b .en) := by
  show Spec (tile3 xm _ ym _ yp _)
  exact spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    (Or.inl (by simp [rface]; decide))

theorem spec_branch : Spec (rawTile p s b .branch) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_branchBack : Spec (rawTile p s b .branchBack) := by
  show Spec (tile2 xp _ (if b then yp else ym) _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl
    (Or.inl (by cases b <;> simp [rface] <;> decide))

theorem spec_branchLow : Spec (rawTile p s b .branchLow) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec_lu p s b
  · exact spec_ln p s b
  · exact spec_pb p s b
  · exact spec_bl p s b
  · exact spec_en p s b
  · exact spec_branch p s b
  · exact spec_branchBack p s b
  · exact spec_branchLow p s b

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

theorem spec_start : Spec (startTile p s b) := by
  cases p
  · show Spec (tile2 xp _ zp _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · show Spec (tile2 xp _ xm _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_startSecond : Spec (startSecondTile p s b) := by
  show Spec (tile2 xp _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bridgeStart : Spec (bridgeStartTile p s b) := by
  show Spec (tile2 zm _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_corner : Spec (northCornerTile p s b) := by
  show Spec (tile2 zm _ yp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_run (i : ℕ) (hi : i < kOf (transition p s b)) : Spec (runNF (transition p s b) i) := by
  unfold runNF
  refine spec_tile2 (by decide) ?_ rfl (Or.inl ?_)
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs <;> simp [rface] <;> decide

theorem spec_bridge0 : Spec (bridge0NF (transition p s b)) :=
  spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_term : Spec (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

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

theorem spec_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec_tile2 hio ?_ rfl (Or.inl ?_)
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · rw [rface_bridge1, h1, rout_cDown]
      decide
    · rw [rface_ret]
      exact (show rin p (step s b).1 (i + 1) ≠ rout p (step s b).1 i by
        rw [ret_in_succ p _ i h2]; exact (ne_opposite _).symm)
    · rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      decide

theorem spec_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec_tile2 hio ?_ ?_ (Or.inl ?_)
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · rw [rface_ret]
      exact (show rin p (step s b).1 (cDown p (step s b).1 + 1 + 1) ≠
          rout p (step s b).1 (cDown p (step s b).1 + 1) by
        rw [ret_in_succ p _ _ h2]; exact (ne_opposite _).symm)
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec_bridge1 : Spec (bridge1NF (transition p s b)) := by
  refine spec_tile2 (by decide) rfl rfl (Or.inl ?_)
  rw [rface_bridge1]
  decide

end Return

theorem spec_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec (loNF p q k) := by
  unfold loNF
  refine spec_tile2 (by decide) ?_ ?_ (Or.inl ?_)
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · simp [rface]; decide
    · simp only [rface]
      split_ifs <;> decide

theorem guide_eq (p : Parity) (n : State) (i : Fin 63) :
    guideTile p n i = tile2 (gin i) (.guide p n (incoming i)) (gout i) (.guide p n (outgoing i)) :=
  rfl

theorem spec_guide (p : Parity) (n : State) (i : Fin 63) : Spec (guideTile p n i) := by
  rw [guide_eq]
  refine spec_tile2 (guide_in_ne_out i) ?_ ?_ (Or.inl ?_)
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
  · by_cases hl : i.val + 1 < 63
    · simp only [outgoing, hl, ↓reduceDIte, rface]
      exact (show gin ⟨i.val + 1, hl⟩ ≠ gout i by
        rw [guide_in_succ i hl]; exact (ne_opposite _).symm)
    · have : i = 62 := Fin.ext (by have := i.isLt; omega)
      subst this
      show xm ≠ gout 62
      rw [gout_last]
      decide

theorem spec_fork (p : Parity) (n : State) : Spec (forkT p n) :=
  spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide)) (Or.inr rfl)

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem spec_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner false s b
    · rw [run_eq]
      exact spec_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner true s b
    · rw [run_eq]
      exact spec_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))

theorem spec_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) : Spec x := by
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
  · exact spec_bridge0 p s b
  · exact spec_raw_store p s b q0 t hm

theorem spec_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec x := by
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
      exact spec_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec_ret_in p s b (by omega)
    · exact spec_ret p s b i.val hlt hci

theorem spec_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec x := by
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
      exact spec_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 1 (by decide)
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
      exact spec_lo false _ 2 (by decide)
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
    exact spec_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station is decoded consistently.** -/
theorem spec_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec_reader p s b q x h
  · exact spec_store p s b q x h
  · exact spec_return p s b q x h
  · exact spec_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec_fork p (step s b).2

end Station

/-- **The PROBE station decoder is consistent on the typed station stock.** -/
theorem D_ok : DecoderOK Tile.Construction.Prefix.ProbeFamily.stationFamily.stock D := by
  intro x hx f l hf
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec_station p s b q x hm f l hf

end Tile.Construction.Probe.TailRouteProbeDecoder



end

-- source: Tile.Construction.Probe.StationFaces
section

set_option autoImplicit false

namespace Tile.Construction.Probe.StationFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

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

end Tile.Construction.Probe.StationFaces



end

-- source: Tile.Construction.Probe.StationChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.StationChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing thisPoint)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece)

theorem chain_join {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} (x y : α)
    (h₁ : List.IsChain R l₁) (h₂ : List.IsChain R l₂)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hxy : R x y) :
    List.IsChain R (l₁ ++ l₂) := by
  refine List.isChain_append.mpr ⟨h₁, h₂, fun a ha b hb => ?_⟩
  rw [hx, Option.mem_def, Option.some.injEq] at ha
  rw [hy, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  exact hxy

section Station

variable (p : Parity) (s : State) (b : Bool)

end Station

end Tile.Construction.Probe.StationChain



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

-- source: Tile.Construction.Probe.TailProbeUnion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Probe.TailRouteProbeDecoder (D rface rcv)

open Tile.Construction.Probe.TailProbeUnionGrammar

/-- A reset-start handoff is outside the station receiver decoder's domain. -/
theorem decoded_resetStart_false (d : Direction 3) (p : Bool) (k : ResetKey)
    (v : PhysicalTile 3 Label) (h : D d (.resetStart p k) = some v) : False := by
  simp [D, rcv] at h

/-- The station's head-level LO receiver is below its producer, not above it. -/
theorem decoded_lo3_zp_false (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (v : PhysicalTile 3 Label) (h : D zp (.north (.lo p s 3)) = some v) : False := by
  simp [D, rface, zp, zm] at h

/-- A reset launch is exposed only on `zp`, including arbitrary serial indices. -/
theorem reset_launch_zp (r : Tile.Construction.Prefix.ProbeResetLN.Role) (e : Direction 3)
    (p : Bool)
    (h : Tile.Construction.Prefix.ProbeResetLN.typedFaces r e = some (.launch p)) : e = zp := by
  cases r with
  | serial q ph i =>
      change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i e = some (.launch p) at h
      rw [Tile.Construction.Probe.TailRouteReset.serial_eq] at h
      change (if e = Tile.Construction.Probe.TailRouteReset.outFace ph i then
        some (Tile.Construction.Probe.TailRouteReset.outPort q ph i)
        else if e = Tile.Construction.Probe.TailRouteReset.inFace ph i then
          some (Tile.Construction.Probe.TailRouteReset.inPort q ph i) else none) =
              some (.launch p) at h
      by_cases ho : e = Tile.Construction.Probe.TailRouteReset.outFace ph i
      · rw [if_pos ho] at h
        have hp := Option.some.inj h
        change (if i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length then
          Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph i.val
          else Tile.Construction.Prefix.ProbeResetLN.finalPort q ph) = .launch p at hp
        by_cases hn : i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length
        · rw [if_pos hn] at hp
          cases hp
        · rw [if_neg hn] at hp
          have hph : ph = .head := by
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.finalPort] at hp
            all_goals first | rfl | cases hp
          subst hph
          simpa only [Tile.Construction.Probe.TailRouteReset.outFace, dif_neg hn,
            Tile.Construction.Prefix.ProbeResetLN.finalDirection] using ho
      · rw [if_neg ho] at h
        by_cases hi : e = Tile.Construction.Probe.TailRouteReset.inFace ph i
        · rw [if_pos hi] at h
          have hp := Option.some.inj h
          change (if i.val = 0 then Tile.Construction.Prefix.ProbeResetLN.firstPort q ph
            else Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph (i.val - 1)) = .launch p at hp
          by_cases hz : i.val = 0
          · rw [if_pos hz] at hp
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.firstPort]
                            at hp <;> cases hp
          · rw [if_neg hz] at hp
            cases hp
        · rw [if_neg hi] at h
          cases h
  | fork q first =>
      simp only [Tile.Construction.Prefix.ProbeResetLN.typedFaces,
          Tile.Construction.Prefix.ProbeResetLN.forkTile] at h
      split_ifs at h <;> cases h
  | guard => cases h

/-- No complete reset-family tile answers a successful typed station query.
The retained physical reset is a subfamily, so this also excludes every
retained reset receiver without inspecting its keep predicate. -/
theorem reset_no_decoded_face (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Prefix.ProbeResetLN.family.stock)
    (hface : x d = some (labelSpell l)) : False := by
  obtain ⟨r, hr⟩ := (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff x).mp hx
  subst hr
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some (labelSpell l) at hface
  obtain ⟨g, hg, hspell⟩ := Option.map_eq_some_iff.mp hface
  rcases spell_eq_probe_cases g l hspell with
    ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact decoded_resetStart_false d p .continueKey v hdec
  · exact decoded_resetStart_false d p .terminalKey v hdec
  · have hd := reset_launch_zp r d p hg
    subst hd
    exact decoded_lo3_zp_false (!p) .head v hdec

end Tile.Construction.Probe.TailProbeUnion



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- Decrementing the value field leaves the physical row length fixed. -/
theorem probeTail_length_succ (ds : List Bool) (k : ℕ) :
    (probeTail ds (k + 1)).length = (probeTail ds k).length := by
  rw [probeTail_length, probeTail_length]

/-- Consecutive template offsets differ by exactly one generation. -/
theorem rowOffset_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowOffset n m ds (k + 1) =
      Position.translate (rowOffset n m ds k) (pos 0 17 0) := by
  funext i
  fin_cases i <;>
    simp [rowOffset, probeTail_length_succ, Position.translate_apply, pos] <;> ring

end Tile.Construction.Probe.RowFrame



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

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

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

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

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

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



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

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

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

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

end

end Tile.Construction.Tower.PredCell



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

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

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

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem strength_pos (l : String) : 0 < (simulator code hcode hseed).glue.strength l := by
  have h := Tile.Construction.Platform.Platform.glue_positive l
  rw [show (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue from
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []]
  exact h

theorem place_step (c : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    c.place (Position.translate d.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step (c.place p) :=
  (Tile.Construction.Family.FamNativeIntake.laneFrame code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)).step p d

end

end Tile.Construction.Intake.Chain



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

open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)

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

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece)

theorem station_last (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).getLast? = some (pos 31 1 0, forkTile p s b) := by
  have he : stationPiece p s b =
      (readerPiece p s b ++ startL p s b ++ runL p s b ++ [storeBridge p s b] ++
        termL p s b ++ retA p s b ++ [returnBridge p s b] ++ retB p s b ++
        loL p s b ++ guidePiece p (step s b).2) ++ [(pos 31 1 0, forkTile p s b)] := by
    rw [station_eq]
    simp only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]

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

theorem probe_pass_nil (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) :
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s [] = [] :=
  Tile.Construction.Passes.Driver.Driver.passSchedule.eq_1 ..

theorem placed_station_last (c : ReceiverContext code) (v : Position 3)
    (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map (placedMove c v)).getLast? =
      some (placedMove c v (pos 31 1 0, forkTile p s b)) := by
  rw [List.getLast?_map, station_last]
  rfl

theorem probe_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w)).map
          (placedPlacement c v)).getLast? =
    some (placedMove c v (pos 31 1 0,
      forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (lastPair s b w).1
          (lastPair s b w).2)) := by
  induction w generalizing s b with
  | nil =>
    rw [probe_pass_cons, List.map_append, probe_pass_nil, List.map_nil, List.append_nil,
      probe_station_eq, placed_station_last]
    have hz : Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        p).origin 0) = v := by
      change Position.translate v 0 = v
      funext a
      simp [Position.translate]
    simp only [List.length_nil]
    rw [hz]
    rfl
  | cons b' w ih =>
    rw [probe_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

end

end Tile.Construction.Probe.ForwardChain



end

-- source: Tile.Construction.Reset.ForwardChain
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.History

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points serialTile)

open Tile.Construction.Probe.TailRouteReset (phaseMove outFace inFace inPort outPort)

open Tile.Construction.Prefix.ProbeTailRoutePt (cp nbr_translate toward_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem phase_successor (p : Bool) (ph : Phase) (v : Position 3) (i : Nat)
    (hi : i + 1 < (points ph).length) :
    PortLink (phaseMove p ph v ⟨i, by omega⟩) (phaseMove p ph v ⟨i + 1, hi⟩) := by
  let a : Fin (points ph).length := ⟨i, by omega⟩
  let b : Fin (points ph).length := ⟨i + 1, hi⟩
  have hin : inFace ph b = (outFace ph a).opposite := by
    rw [Tile.Construction.Probe.TailRouteReset.inFace_eq ph b (by simp only [b]; omega),
      Tile.Construction.Probe.TailRouteReset.outFace_next ph a hi]
    simp only [a, b, Nat.add_sub_cancel]
  refine ⟨outFace ph a, ?_, .edge p ph i, ?_, ?_⟩
  · change nbr (Position.translate v (cp (points ph)[i])) (outFace ph a) =
      Position.translate v (cp (points ph)[i + 1])
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Probe.TailRouteReset.outFace_next ph a hi]
    exact congrArg (Position.translate v)
      (toward_nbr _ _ (Tile.Construction.Probe.TailRouteReset.unit_next ph i hi))
  · change serialTile p ph a (outFace ph a) = some (.edge p ph i)
    rw [Tile.Construction.Probe.TailRouteReset.serial_out]
    simp only [outPort, a, hi, ↓reduceIte]
  · change serialTile p ph b (outFace ph a).opposite = some (.edge p ph i)
    rw [← hin, Tile.Construction.Probe.TailRouteReset.serial_in]
    simp only [inPort, b, Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte]

/-- All source reset phases are serial, at any translation. -/
theorem phase_chain (p : Bool) (ph : Phase) (v : Position 3) :
    List.IsChain PortLink ((List.finRange (points ph).length).map (phaseMove p ph v)) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  simp only [List.length_map, List.length_finRange] at hi
  simp only [List.getElem_map, List.getElem_finRange]
  exact phase_successor p ph v i hi

theorem phase_first_face (p : Bool) (ph : Phase) :
    serialTile p ph (firstIndex ph) (inFace ph (firstIndex ph)) =
      some (Tile.Construction.Prefix.ProbeResetLN.firstPort p ph) := by
  rw [Tile.Construction.Probe.TailRouteReset.serial_in]
  rfl

theorem phase_last_face (p : Bool) (ph : Phase) :
    serialTile p ph (lastIndex ph) (Tile.Construction.Prefix.ProbeResetLN.finalDirection ph) =
      some (Tile.Construction.Prefix.ProbeResetLN.finalPort p ph) := by
  have hn : ¬ (lastIndex ph).val + 1 < (points ph).length := by
    have := Tile.Construction.Probe.TailRouteReset.phase_length_pos ph
    simp only [lastIndex]
    omega
  rw [← Tile.Construction.Probe.TailRouteReset.outFace_last ph (lastIndex ph) hn,
    Tile.Construction.Probe.TailRouteReset.serial_out]
  simp only [outPort, hn, ↓reduceIte]

theorem tail_fork (p : Bool) :
    PortLink (phaseMove p .tail (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex .tail))
      (forkMove p true) := by
  refine ⟨Tile.Checker.TreeStock.xm, ?_, .tailFork p, phase_last_face p .tail, ?_⟩
  · change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
      (cp (points .tail)[(lastIndex .tail).val])) Tile.Checker.TreeStock.xm =
        Tile.Checker.TreeStock.pos 31 8 5
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
      Direction.opposite, AxisSign.opposite]

theorem first_fork_lower (p : Bool) :
    PortLink (forkMove p true)
      (phaseMove p .lowerFirst (Tile.Checker.TreeStock.pos 31 0 0) (firstIndex .lowerFirst)) := by
  refine ⟨Tile.Checker.TreeStock.zm, ?_, .lower p true, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos 31 8 5) Tile.Checker.TreeStock.zm =
      Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
        (cp (points .lowerFirst)[(firstIndex .lowerFirst).val])
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerFirst
    have hd : inFace .lowerFirst (firstIndex .lowerFirst) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem middle_fork_lower (p : Bool) :
    PortLink (forkMove p false)
      (phaseMove p .lowerMiddle (Tile.Checker.TreeStock.pos (-1) 0 0)
          (firstIndex .lowerMiddle)) := by
  refine ⟨Tile.Checker.TreeStock.zm, ?_, .lower p false, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos (-1) 8 5) Tile.Checker.TreeStock.zm =
      Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
        (cp (points .lowerMiddle)[(firstIndex .lowerMiddle).val])
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .lowerMiddle
    have hd : inFace .lowerMiddle (firstIndex .lowerMiddle) = Tile.Checker.TreeStock.zp := by decide
    rw [hd] at hf
    exact hf

theorem lower_west (p : Bool) (first : Bool) :
    PortLink
      (phaseMove p (if first then .lowerFirst else .lowerMiddle)
        (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex (if first
            then .lowerFirst else .lowerMiddle)))
      (phaseMove p .west (Tile.Checker.TreeStock.pos 31 0 0) (firstIndex .west)) := by
  cases first
  all_goals refine ⟨Tile.Checker.TreeStock.xm, ?_, .westIn p, ?_, ?_⟩
  all_goals first
    | (change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _))
          Tile.Checker.TreeStock.xm =
        Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _); decide)
    | exact phase_last_face p _
    | (have hf := phase_first_face p .west
       have hd : inFace .west (firstIndex .west) = Tile.Checker.TreeStock.xp := by decide
       rw [hd] at hf
       exact hf)

theorem west_fork (p : Bool) :
    PortLink (phaseMove p .west (Tile.Checker.TreeStock.pos 31 0 0) (lastIndex .west))
      (forkMove p false) := by
  refine ⟨Tile.Checker.TreeStock.xm, ?_, .arrive p, phase_last_face p .west, ?_⟩
  · change nbr (Position.translate (Tile.Checker.TreeStock.pos 31 0 0)
      (cp (points .west)[(lastIndex .west).val])) Tile.Checker.TreeStock.xm =
        Tile.Checker.TreeStock.pos (-1) 8 5
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xm,
      Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp,
      Direction.opposite, AxisSign.opposite]

theorem fork_head (p : Bool) :
    PortLink (forkMove p false)
      (phaseMove p .head (Tile.Checker.TreeStock.pos (-1) 0 0) (firstIndex .head)) := by
  refine ⟨Tile.Checker.TreeStock.zp, ?_, .upper p, ?_, ?_⟩
  · change nbr (Tile.Checker.TreeStock.pos (-1) 8 5) Tile.Checker.TreeStock.zp =
      Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
        (cp (points .head)[(firstIndex .head).val])
    decide
  · simp [forkMove, Tile.Construction.Prefix.ProbeResetLN.forkTile, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.zp]
  · have hf := phase_first_face p .head
    have hd : inFace .head (firstIndex .head) = Tile.Checker.TreeStock.zm := by decide
    rw [hd] at hf
    exact hf

/-- The installed map preserves a reset port's closed source spelling. -/
theorem installed_face (side : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3)
    (g : Port) (ht : t e = some g) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell t)
      (Tile.Construction.Family.OwnedFrame.turnJ (side + 2) e) =
        some (Tile.Construction.Frames.Frozen.label (side + 2)
            (Tile.Construction.Prefix.ProbeResetLN.spell g)) := by
  exact Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face (side + 2)
    (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell t) e
        (Tile.Construction.Prefix.ProbeResetLN.spell g)
    (Tile.Construction.Prefix.EvenSourceLabels.resetSpell_shaped g).2
    (by rw [GlueLift.liftTile_apply, ht]; rfl)

theorem finMap_head {α : Type} (n : Nat) (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).head? = some (f ⟨0, hn⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_finRange]
    exact hn)]
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

theorem finMap_last {α : Type} (n : Nat) (hn : 0 < n) (f : Fin n → α) :
    ((List.finRange n).map f).getLast? = some (f ⟨n - 1, by omega⟩) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_finRange]
    omega)]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  rfl

theorem join_fin {α : Type} {R : α → α → Prop} (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (f : Fin n → α) (g : Fin m → α)
    (hf : List.IsChain R ((List.finRange n).map f))
    (hg : List.IsChain R ((List.finRange m).map g))
    (hlink : R (f ⟨n - 1, by omega⟩) (g ⟨0, hm⟩)) :
    List.IsChain R (((List.finRange n).map f) ++ ((List.finRange m).map g)) :=
  Tile.Construction.Probe.StationChain.chain_join _ _ hf hg (finMap_last n hn f)
      (finMap_head m hm g) hlink

theorem finRange_one : List.finRange 1 = [0] := rfl

theorem west_length : (points .west).length = 30 :=
  Tile.Construction.Prefix.Stitch.reset_path_lengths .west

theorem return_origin (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (k : Nat) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k =
      Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col k) := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases a <;>
    simp [Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS,
        Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.col,
      Tile.Checker.TreeStock.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A typed reset bond is a real positive bond of the installed receiver schedule. -/
theorem installed_link (c : ReceiverContext code) (v : Position 3)
    {a b : PhysicalMove 3 Port} (h : PortLink a b) :
    Link hcode hseed (installedMove c v a) (installedMove c v b) := by
  obtain ⟨out, hp, g, ha, hb⟩ := h
  have hback : Position.translate out.opposite.step b.1 = a.1 := by
    rw [← hp]
    exact nbr_nbr_opposite a.1 out
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn out.opposite, ?_, ?_⟩
  · change Position.translate _ (c.place (Position.translate v b.1)) =
      c.place (Position.translate v a.1)
    rw [← place_step]
    congr 1
    rw [← hback]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn
        (Tile.Construction.Prefix.ProbeResetLN.spell g), ?_, ?_, strength_pos _⟩
    · exact installed_face c.side b.2 out.opposite g hb
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp, Direction.opposite_opposite]
      exact installed_face c.side a.2 out g ha

theorem installed_chain (c : ReceiverContext code) (v : Position 3)
    (route : List (PhysicalMove 3 Port)) (hc : List.IsChain PortLink route) :
    List.IsChain (Link hcode hseed) (route.map (installedMove c v)) :=
  (List.isChain_map _).mpr (hc.imp fun _ _ h => installed_link c v h)

theorem phase_installed_chain (c : ReceiverContext code) (v w : Position 3)
    (p : Bool) (ph : Phase) :
    List.IsChain (Link hcode hseed)
      (((List.finRange (points ph).length).map (phaseMove p ph w)).map (installedMove c v)) :=
  installed_chain c v _ (phase_chain p ph w)

/-- An exact occurrence-index bridge transports a source phase without changing its list. -/
theorem source_phase_chain (c : ReceiverContext code) (v w : Position 3)
    (p : Bool) (ph : Phase) (n : Nat) (f : Fin n → PhysicalMove 3 String)
    (hlen : (points ph).length = n)
    (hf : ∀ i, f i =
      (Position.translate w (cp ((points ph)[i.val]'(by rw [hlen]; exact i.isLt))),
        GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
          (serialTile p ph ⟨i.val, by rw [hlen]; exact i.isLt⟩))) :
    List.IsChain (Link hcode hseed)
      (((List.finRange n).map f).map (placedSourceMove c v)) := by
  have he : ((List.finRange n).map f).map (placedSourceMove c v) =
      ((List.finRange (points ph).length).map (phaseMove p ph w)).map (installedMove c v) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, hlen]
    · intro i hi hj
      simp only [List.length_map, List.length_finRange] at hi hj
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hf]
      rfl
  rw [he]
  exact phase_installed_chain c v w p ph

/-- The actual thirteen tail source occurrences form an installed chain. -/
theorem tail_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 13).map (Tile.Construction.Reset.TailHead.tailSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.TailHead.parityBit p) .tail 13
        (Tile.Construction.Reset.TailHead.tailSourceMove p)
    Tile.Construction.Reset.TailHead.sourceTail_length (fun _ => rfl)

/-- The actual fifty-one head source occurrences form an installed chain. -/
theorem head_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 51).map (Tile.Construction.Reset.TailHead.headSourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos (-1) 0 0)
    (Tile.Construction.Reset.TailHead.parityBit p) .head 51
        (Tile.Construction.Reset.TailHead.headSourceMove p)
    Tile.Construction.Reset.TailHead.sourceHead_length (fun _ => rfl)

/-- The actual first lower path forms an installed chain. -/
theorem lower_first_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (Tile.Construction.Reset.LowerFirst.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst 47
        (Tile.Construction.Reset.LowerFirst.sourceMove p)
    Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length (fun _ => rfl)

/-- The actual middle lower path forms an installed chain. -/
theorem lower_middle_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 47).map (Tile.Construction.Reset.LowerMiddle.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle 47
        (Tile.Construction.Reset.LowerMiddle.sourceMove p)
    Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length (fun _ => rfl)

/-- The actual thirty west-path occurrences form an installed chain. -/
theorem west_source_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed)
      (((List.finRange 30).map (Tile.Construction.Reset.West.sourceMove p)).map
        (placedSourceMove c v)) :=
  source_phase_chain c v (Tile.Checker.TreeStock.pos 31 0 0)
    (Tile.Construction.Reset.West.parityBit p) .west 30 (Tile.Construction.Reset.West.sourceMove p)
    (Tile.Construction.Prefix.Stitch.reset_path_lengths .west) (fun _ => rfl)

theorem fork_source_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p first) =
      installedMove c v (forkMove (Tile.Construction.Reset.TailHead.parityBit p) first) := rfl

theorem tail_fork_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p ⟨12, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true)) := by
  have he (i : Fin 13) : placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p
      i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.TailHead.parityBit p) .tail
        (Tile.Checker.TreeStock.pos 31 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.TailHead.sourceTail_length]; exact i.isLt⟩) :=
            rfl
  rw [he, fork_source_eq]
  have hi : (⟨12, by rw [Tile.Construction.Reset.TailHead.sourceTail_length]; decide⟩ :
      Fin (points .tail).length) =
      lastIndex .tail := by
    apply Fin.ext
    simp only [lastIndex, Tile.Construction.Reset.TailHead.sourceTail_length]
  rw [hi]
  exact installed_link c v (tail_fork (Tile.Construction.Reset.TailHead.parityBit p))

theorem first_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true))
      (placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p 0)) := by
  have he (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst
        (Tile.Checker.TreeStock.pos 31 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; exact
                        i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  exact installed_link c v (first_fork_lower (Tile.Construction.Reset.TailHead.parityBit p))

theorem lower_west_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    Link hcode hseed
      (placedSourceMove c v (if first then Tile.Construction.Reset.LowerFirst.sourceMove p
                                              ⟨46, by decide⟩
        else Tile.Construction.Reset.LowerMiddle.sourceMove p ⟨46, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) := by
  cases first
  · have hl (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerMiddle.sourceMove p
      i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle
          (Tile.Checker.TreeStock.pos 31 0 0)
              ⟨i.val, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; exact
                          i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [Bool.false_eq_true, if_false]
    rw [hl, hw]
    have hi : (⟨46, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; decide⟩ :
        Fin (points .lowerMiddle).length) =
        lastIndex .lowerMiddle := by
      apply Fin.ext
      simp only [lastIndex, Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]
    rw [hi]
    exact installed_link c v (lower_west (Tile.Construction.Reset.LowerMiddle.parityBit p) false)
  · have hl (i : Fin 47) : placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p
      i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.LowerFirst.parityBit p) .lowerFirst
          (Tile.Checker.TreeStock.pos 31 0 0)
              ⟨i.val, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; exact
                          i.isLt⟩) := rfl
    have hw (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
        installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
          (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
    simp only [if_true]
    rw [hl, hw]
    have hi : (⟨46, by rw [Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]; decide⟩ :
        Fin (points .lowerFirst).length) =
        lastIndex .lowerFirst := by
      apply Fin.ext
      simp only [lastIndex, Tile.Construction.Reset.LowerFirst.sourceLowerFirst_length]
    rw [hi]
    exact installed_link c v (lower_west (Tile.Construction.Reset.LowerFirst.parityBit p) true)

theorem west_fork_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p ⟨29, by decide⟩))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  have he (i : Fin 30) : placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.West.parityBit p) .west
        (Tile.Checker.TreeStock.pos 31 0 0) ⟨i.val, by rw [west_length]; exact i.isLt⟩) := rfl
  rw [he, fork_source_eq]
  have hi : (⟨29, by decide⟩ : Fin (points .west).length) = lastIndex .west := by
    apply Fin.ext
    rfl
  rw [hi]
  exact installed_link c v (west_fork (Tile.Construction.Reset.West.parityBit p))

theorem fork_head_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.headSourceMove p 0)) := by
  have he (i : Fin 51) : placedSourceMove c v (Tile.Construction.Reset.TailHead.headSourceMove p
      i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.TailHead.parityBit p) .head
        (Tile.Checker.TreeStock.pos (-1) 0 0)
            ⟨i.val, by rw [Tile.Construction.Reset.TailHead.sourceHead_length]; exact i.isLt⟩) :=
            rfl
  rw [he, fork_source_eq]
  exact installed_link c v (fork_head (Tile.Construction.Reset.TailHead.parityBit p))

theorem middle_fork_lower_installed (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (Tile.Construction.Reset.LowerMiddle.sourceMove p 0)) := by
  have he (i : Fin 47) :
      placedSourceMove c (Position.translate v (Tile.Checker.TreeStock.pos (-32) 0 0))
        (Tile.Construction.Reset.LowerMiddle.sourceMove p i) =
      installedMove c v (phaseMove (Tile.Construction.Reset.LowerMiddle.parityBit p) .lowerMiddle
        (Tile.Checker.TreeStock.pos (-1) 0 0)
        ⟨i.val, by rw [Tile.Construction.Reset.LowerMiddle.sourceLowerMiddle_length]; exact
                    i.isLt⟩) := by
    apply Prod.ext
    · change c.place (Position.translate (Position.translate v
        (Tile.Checker.TreeStock.pos (-32) 0 0))
          (Position.translate (Tile.Checker.TreeStock.pos 31 0 0) (cp _))) =
        c.place (Position.translate v (Position.translate (Tile.Checker.TreeStock.pos (-1) 0 0)
            (cp _)))
      congr 1
      funext a
      fin_cases a <;> simp only [Position.translate, Pi.add_apply, Tile.Checker.TreeStock.pos,
        Tile.Construction.Reset.LowerMiddle.lowerMiddleIndex, Fin.val_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num <;> ring
    · rfl
  rw [he, fork_source_eq]
  exact installed_link c v (middle_fork_lower (Tile.Construction.Reset.TailHead.parityBit p))

/-- The exact installed tail includes its first fork. -/
theorem tail_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side
        p).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  have hf := tail_source_chain (hcode := hcode) (hseed := hseed) c v p
  rw [List.map_map] at hf
  have h := join_fin 13 1 (by decide) (by decide)
    (fun i => placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p i))
    (fun _ => placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true))
    hf (List.isChain_singleton _) (tail_fork_installed c v p)
  simpa only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, finRange_one, Function.comp_def,
        Tile.Construction.Prefix.ProbeTailDrivers.renderMove,
    placedSourceMove] using h

/-- One exact installed reset column: lower phase, west phase, and middle fork. -/
theorem column_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p
        first).map fun a =>
      (c.place (Position.translate v a.1), a.2)) := by
  let lower : Fin 47 → PhysicalMove 3 String := fun i =>
    if first then Tile.Construction.Reset.LowerFirst.sourceMove p i else
                    Tile.Construction.Reset.LowerMiddle.sourceMove p i
  have hl : List.IsChain (Link hcode hseed)
      ((List.finRange 47).map fun i => placedSourceMove c v (lower i)) := by
    cases first
    · simpa only [lower, Bool.false_eq_true, if_false, List.map_map, Function.comp_def] using
        lower_middle_source_chain (hcode := hcode) (hseed := hseed) c v p
    · simpa only [lower, if_true, List.map_map, Function.comp_def] using
        lower_first_source_chain (hcode := hcode) (hseed := hseed) c v p
  have hw := west_source_chain (hcode := hcode) (hseed := hseed) c v p
  rw [List.map_map] at hw
  have hwest := join_fin 30 1 (by decide) (by decide)
    (fun i => placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i))
    (fun _ => placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false))
    hw (List.isChain_singleton _) (west_fork_installed c v p)
  simp only [finRange_one, List.map_cons, List.map_nil] at hwest
  have hhead : (((List.finRange 30).map fun i =>
      placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p i)) ++
      [placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)]).head? =
        some (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) := by
    rw [List.head?_append, finMap_head 30 (by decide)]
    rfl
  have hall := Tile.Construction.Probe.StationChain.chain_join
    (placedSourceMove c v (lower ⟨46, by decide⟩))
    (placedSourceMove c v (Tile.Construction.Reset.West.sourceMove p 0)) hl hwest
    (finMap_last 47 (by decide) _) hhead (lower_west_installed c v p first)
  cases first <;>
    simpa only [Tile.Construction.Prefix.ProbeTailDrivers.colS, lower, Bool.false_eq_true, if_false,
        if_true,
      List.map_append, List.map_map, List.map_cons, List.map_nil, finRange_one,
      Function.comp_def, Tile.Construction.Prefix.ProbeTailDrivers.renderMove, placedSourceMove,
          List.append_assoc] using hall

theorem tail_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p true)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map (laneMove c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.colS, List.map_append, List.map_map,
      List.map_cons,
    List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem column_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map (laneMove c v)).head? =
      some (laneMove c v (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p first)) := by
  cases first <;>
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.colS, Bool.false_eq_true, if_false,
        if_true,
      List.map_append, List.map_map]
  all_goals rw [List.head?_append, List.head?_append, finMap_head 47 (by decide)]
  all_goals rfl

theorem return_station_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (k : Nat) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).stationSchedule
      (simulator code hcode hseed) first b k).map (lanePlacement c v)) =
      (Tile.Construction.Prefix.ProbeTailDrivers.colS c.side p first).map
        (laneMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
            c.side p).origin k))) := by
  simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
      Tile.Construction.Passes.Driver.Driver.placed, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate
        (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)) a.1)) =
      c.place (Position.translate (Position.translate v
        ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)) a.1)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

theorem return_offset_map (c : ReceiverContext code) (v offset : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).offset offset).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c v) =
    ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first w).map (lanePlacement c
          (Position.translate v offset)) := by
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p) offset first w, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate offset a.position)) =
      c.place (Position.translate (Position.translate v offset) a.position)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

/-- Consecutive return columns use the middle lower path one pitch west. -/
theorem return_seam (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (k : Nat) :
    Link hcode hseed
      (placedSourceMove c
          (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin (k + 1)))
        (Tile.Construction.Reset.TailHead.forkSourceMove p false))
      (laneMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
          c.side p).origin k))
        (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p false)) := by
  have hpos : Position.translate
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin (k + 1)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) =
      Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin k) := by
    rw [Tile.Construction.Passes.Driver.Driver.origin_succ]
    change Position.translate (Position.translate v
      (Position.translate (Tile.Checker.TreeStock.pos 32 0 0)
        ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k)))
      (Tile.Checker.TreeStock.pos (-32) 0 0) = _
    funext a
    fin_cases a <;> dsimp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  have h := middle_fork_lower_installed (hcode := hcode) (hseed := hseed) c
    (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin
        (k + 1))) p
  rw [hpos] at h
  exact h

theorem return_pass_cons (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first b : Bool) (w : List Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first (b :: w) =
      (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).stationSchedule
        (simulator code hcode hseed) first b w.length ++
      (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
          (simulator code hcode hseed) false w :=
  (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule_cons _ first b w

theorem return_pass_nil (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (first : Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule (simulator code hcode hseed) first [] =
      [] :=
  Tile.Construction.Passes.Driver.Driver.passSchedule.eq_1 ..

/-- The exact first move of any nonempty return-driver pass. -/
theorem return_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).head? =
      some
          (laneMove c
          (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin w.length))
        (Tile.Construction.Prefix.ProbeTailDrivers.colFirstS c.side p first)) := by
  simp only [return_pass_cons, List.map_append, return_station_eq,
    List.head?_append, column_head, Option.some_or]

/-- The last move of every nonempty return pass is its westmost middle fork. -/
theorem return_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
      (simulator code hcode hseed) first (b :: w)).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  induction w generalizing first b with
  | nil =>
    simp only [return_pass_cons, return_pass_nil, List.map_append, List.map_nil, List.length_nil,
      List.append_nil, return_station_eq, column_last,
          Tile.Construction.Passes.Driver.Driver.origin_zero,
      Tile.Construction.Passes.Driver.translate_zero]
    congr 2
    funext a
    simp [Position.translate]
  | cons b' w ih =>
    rw [return_pass_cons, List.map_append, List.getLast?_append, ih]
    rfl

/-- Every actual return-driver pass is serial, including all intercolumn seams. -/
theorem return_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) (w : List Bool) :
    List.IsChain (Link hcode hseed)
      (((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).passSchedule
        (simulator code hcode hseed) first w).map (lanePlacement c v)) := by
  induction w generalizing first with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    rw [return_pass_cons, List.map_append, return_station_eq]
    have hc := column_installed_chain (hcode := hcode) (hseed := hseed) c
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
          p).origin w.length)) p first
    cases w with
    | nil =>
      rw [return_pass_nil, List.map_nil, List.append_nil]
      exact hc
    | cons b' w =>
      exact Tile.Construction.Probe.StationChain.chain_join _ _ hc (ih false)
        (column_last c _ p first) (return_pass_head c v p false b' w)
        (return_seam c v p w.length)

theorem reset_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
        List.IsChain (Link hcode hseed) (resetPass (hcode := hcode) (hseed := hseed) c v p n) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  exact return_pass_chain c _ p true _

theorem reset_first_origin (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    Position.translate (Position.translate v (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int)))))
      ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin n) = v := by
  rw [return_origin]
  funext a
  fin_cases a <;> dsimp [Position.translate, Tile.Construction.Chain.Chain.cellPos,
      Tile.Construction.Chain.Chain.col,
    Tile.Checker.TreeStock.pos] <;> ring

theorem reset_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.LowerFirst.sourceMove p 0)) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  simp only [Tile.Construction.Probe.Reset.resetWord, List.replicate_succ, return_pass_head,
    List.length_replicate, reset_first_origin]
  rfl

theorem reset_pass_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
  unfold resetPass Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
  rw [return_offset_map]
  simp only [Tile.Construction.Probe.Reset.resetWord, List.replicate_succ, return_pass_last]

theorem head_map_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (laneMove c v) =
      (List.finRange 51).map (fun i => placedSourceMove c
        (Position.translate v (Tile.Construction.Chain.Chain.cellPos
            (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p i)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.headMovesS, List.map_map]
  apply List.map_congr_left
  intro i hi
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate _ _)) =
      c.place (Position.translate (Position.translate v _) _)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

/-- The full installed reset is one chain: tail, all return columns, then head. -/
theorem reset_installed_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    List.IsChain (Link hcode hseed)
      ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side
          p n).map
        (lanePlacement c v)) := by
  have ht := tail_installed_chain (hcode := hcode) (hseed := hseed) c v p
  change List.IsChain (Link hcode hseed) ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS
      c.side p).map (laneMove c v)) at ht
  have hp := reset_pass_chain (hcode := hcode) (hseed := hseed) c v p n
  have htp := Tile.Construction.Probe.StationChain.chain_join _ _ ht hp (tail_last c v p)
    (reset_pass_head c v p n) (first_fork_lower_installed c v p)
  have hh := head_source_chain (hcode := hcode) (hseed := hseed) c
    (Position.translate v (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int))))) p
  have hlast : (((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map
      (laneMove c v)) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.forkSourceMove p false)) := by
    rw [List.getLast?_append, reset_pass_last]
    rfl
  simp only [List.map_map, Function.comp_def] at hh
  have hall := Tile.Construction.Probe.StationChain.chain_join _ _ htp hh hlast
    (finMap_head 51 (by decide) _) (fork_head_installed c _ p)
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append]
  change List.IsChain (Link hcode hseed)
    ((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p n ++
      (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (laneMove c v))
  rw [head_map_eq]
  simpa only [List.append_assoc] using hall

/-- The context reset list uses the same installed full reset, at its actual row offset. -/
theorem context_reset_chain (c : ReceiverContext code) (row : Fin c.height) :
    List.IsChain (Link hcode hseed) (c.resetMoves hcode hseed row) := by
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
  simp only [List.map_map]
  exact reset_installed_chain c (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
      row.val)
    (Tile.Construction.Probe.RowFrame.rowParity row.val)
        (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length

theorem reset_schedule_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side p
        n).map
      (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.head?_append]
  have hh : (((Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).head? =
      some (placedSourceMove c v (Tile.Construction.Reset.TailHead.tailSourceMove p 0)) := by
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS, List.map_append, List.map_map,
        List.head?_append]
    rw [finMap_head 13 (by omega)]
    rfl
  rw [hh]
  rfl

end

end Tile.Construction.Reset.ForwardChain

namespace Tile.Construction.Reset.ProbeResetSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeTailDrivers

noncomputable section

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Reset.ProbeResetSeams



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

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeState (State step)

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

theorem context_probe_last (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).getLast? = some (probeLast c row.val) := by
  rw [context_probe_eq]
  have he : c.probeWord row.val = true :: (c.probeWord row.val).tail := rfl
  rw [he, Tile.Construction.Probe.ForwardChain.probe_pass_last]
  rfl

theorem context_reset_eq (c : ReceiverContext code) (row : Fin c.height) :
    c.resetMoves hcode hseed row =
      (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val)
            (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length).map
          (Tile.Construction.Reset.ForwardChain.lanePlacement c
            (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) := by
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
  rw [List.map_map]
  rfl

theorem context_reset_head (c : ReceiverContext code) (row : Fin c.height) :
    (c.resetMoves hcode hseed row).head? = some (resetFirst c row.val) := by
  rw [context_reset_eq, Tile.Construction.Reset.ForwardChain.reset_schedule_head]
  rfl

/-- A reset's launch position is the next row's actual first station. -/
theorem probe_first_succ (c : ReceiverContext code) (k : Nat) :
    probeFirst c (k + 1) =
      (c.place (Position.translate (Position.translate
        (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
          (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
        (Tile.Checker.TreeStock.pos (-1) 18 1)),
        Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
            (Tile.Construction.Probe.RowFrame.rowParity k).flip .head) := by
  apply Prod.ext
  · change c.place (Position.translate
      (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds (k + 1))
        ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
            (Tile.Construction.Probe.RowFrame.rowParity (k + 1))).origin
          (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds (k + 1)).length)) _) = _
    rw [Tile.Construction.Probe.RowFrame.rowOffset_succ,
        Tile.Construction.Probe.RowFrame.probeTail_length_succ]
    congr 1
    funext a
    simp only [Position.translate_apply]
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases a <;> dsimp
                        [Position.translate, Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
      Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.col,
          Tile.Checker.TreeStock.pos] <;> ring
  · change Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
      (Tile.Construction.Probe.RowFrame.rowParity (k + 1)) .head = _
    rw [Tile.Construction.Probe.RowFrame.rowParity_succ]

end

end Tile.Construction.Intake.Parents



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

end Birth

section Receiver

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Probe.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Label Parity rawTile readerPos readerPiece labelSpell)

open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile)

open Tile.Construction.Probe.StationChain (TMove FLink)

open Tile.Construction.Probe.StationFaces (inF)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Probe.TailRouteProbeDecoder (D)

open Tile.Construction.Intake.Parents (probeLast resetFirst context_probe_eq context_probe_head context_probe_last context_reset_head)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.ProbeStore (tile2)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (startL runL termL retA retB loL)

open Tile.Construction.Prefix.ProbeGuide (guidePiece)

theorem star_decoded_receiver (j : Fin 4) (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hdec : D d l = some v)
    (producer : PhysicalTile 3 String)
    (hp : producer ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (f : Direction 3)
    (hf : producer f = some (Tile.Construction.Frames.Frozen.label j (labelSpell l)))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hd : x (turn j d) = some (Tile.Construction.Frames.Frozen.label j (labelSpell l))) :
    x = stile j v := by
  obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.station_recv j l producer hp f hf
    (turn j d) x hx hd
  simp only [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨hd, hl⟩
  · obtain ⟨a, ha, rfl, had⟩ := Tile.Construction.Probe.Receivers.station_pull hs hy
    rcases Tile.Construction.Probe.TailRouteProbeDecoder.D_ok a ha d l had with hn | haD
    · rw [hdec] at hn
      cases hn
    · have hav : a = v := Option.some.inj (haD.symm.trans hdec)
      rw [hav]
      rfl
  · exact (Tile.Construction.Probe.TailProbeUnion.reset_no_decoded_face d l v hdec y
      (Tile.Construction.FrameZero.Probe.reset_stock_subset hr) hy).elim
  · subst d
    rcases hl with hl | hl
    · have hl' : l = .north (.lo false .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst l
      exact (Tile.Construction.Probe.TailProbeUnion.decoded_lo3_zp_false false .head v hdec).elim
    · have hl' : l = .north (.lo true .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst l
      exact (Tile.Construction.Probe.TailProbeUnion.decoded_lo3_zp_false true .head v hdec).elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Probe.Registration



end

-- source: Tile.Construction.Reset.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Reset.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn turn_opp)

open Tile.Construction.Passes.Driver

open Tile.Construction.FrameZero.Probe (keepReset)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell rawTile)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces faces spell)

open Tile.Construction.Probe.Receivers (stile rtile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A successful typed RESET decoder identifies the full installed U* receiver.
The U5 producer is needed by the existing whole-U* pullback theorem. -/
theorem star_reset_decoded_receiver
    (j : Fin 4) (g : Port)
    (y0 : PhysicalTile 3 String)
    (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hprod : y0 dy = some (Tile.Construction.Frames.Frozen.label j (spell g)))
    (f : Direction 3) (r' : Role)
    (hdec : Tile.Construction.Probe.TailRouteReset.DR f g = some (typedFaces r'))
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x (turn j f) = some (Tile.Construction.Frames.Frozen.label j (spell g))) :
    x = rtile j r' := by
  obtain ⟨y, rfl, hy, halt⟩ := Tile.Construction.Probe.Receivers.reset_recv j g
    y0 hy0 dy hprod (turn j f) x hx hface
  rw [Equiv.symm_apply_apply] at hy halt
  rcases halt with hs | hr | ⟨_, hlau⟩
  · obtain ⟨a, ha, rfl, l, had, hsp⟩ :=
      Tile.Construction.Probe.Receivers.station_pull_port hs hy
    rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g l hsp with
      ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · have hf : f = yp := Tile.Construction.Probe.StationFaces.rs_face ha had trivial
      subst f
      have hn : Tile.Construction.Probe.TailRouteReset.DR yp (.continueIn q) = none := rfl
      rw [hn] at hdec
      cases hdec
    · have hf : f = yp := Tile.Construction.Probe.StationFaces.rs_face ha had trivial
      subst f
      have hn : Tile.Construction.Probe.TailRouteReset.DR yp (.terminalIn q) = none := rfl
      rw [hn] at hdec
      cases hdec
    · change (none : Option (PhysicalTile 3 Port)) = some (typedFaces r') at hdec
      cases hdec
  · obtain ⟨r, _, rfl, g', hg', hsp⟩ := Tile.Construction.Probe.Receivers.reset_pull hr hy
    have hgg : g' = g := Tile.Construction.Probe.TailSpellReflectReset.spell_injective hsp
    subst g'
    have hr : typedFaces r ∈ Tile.Construction.Probe.TailRouteReset.stockT :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    rcases Tile.Construction.Probe.TailRouteReset.DR_ok _ hr f g hg' with hn | hd
    · rw [hdec] at hn
      cases hn
    · have heq : typedFaces r = typedFaces r' :=
        Option.some.inj (hd.symm.trans hdec)
      have hfaces : faces r = faces r' := by
        funext e
        change (typedFaces r e).map spell = (typedFaces r' e).map spell
        rw [heq]
      exact congrArg (Tile.Construction.Probe.TailOwnPlatform.inst j) hfaces
  · obtain ⟨p, hp⟩ : ∃ p : Bool,
        spell g = labelSpell (.north (.lo p .head 3)) := by
      rcases hlau with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rcases Tile.Construction.Probe.TailProbeUnionGrammar.spell_eq_probe_cases g _ hp with
      ⟨q, _, hl⟩ | ⟨q, _, hl⟩ | ⟨q, rfl, _⟩
    · cases hl
    · cases hl
    · change (none : Option (PhysicalTile 3 Port)) = some (typedFaces r') at hdec
      cases hdec

/-- Both HEAD launch parities, with full installed tile equality. -/
theorem star_head_launch_receiver
    (j : Fin 4) (p : Bool)
    (y0 : PhysicalTile 3 String)
    (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hprod : y0 dy = some (Tile.Construction.Frames.Frozen.label j
      (labelSpell (.north (.lo p .head 3)))))
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x (turn j zm) = some (Tile.Construction.Frames.Frozen.label j
      (labelSpell (.north (.lo p .head 3))))) :
    x = stile j (rawTile p .head false .lu) := by
  exact Tile.Construction.Probe.Registration.star_decoded_receiver j zm
    (.north (.lo p .head 3)) (rawTile p .head false .lu) rfl
    y0 hy0 dy hprod x hx hface

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem probe_first_get (c : ReceiverContext code)
    (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).get
        ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c row⟩ =
      Tile.Construction.Intake.Parents.probeFirst c row.val := by
  have hh := Tile.Construction.Intake.Parents.context_probe_head
    (hcode := hcode) (hseed := hseed) c row
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
    (probe_nonempty (hcode := hcode) (hseed := hseed) c row)] at hh
  rw [List.get_eq_getElem]
  exact Option.some.inj hh

theorem resetAfter_move_next (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    (resetAfter c row i).move =
      (c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩ := by
  simp only [resetAfter, dif_pos hn, ReceiverRole.move]

theorem resetAfter_move_probe (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    (resetAfter c row i).move =
      (c.probeMoves hcode hseed (nextResetRow c row)).get
        ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c
          (nextResetRow c row)⟩ := by
  have hn : ¬ i.val + 1 < (c.resetMoves hcode hseed row).length := by omega
  simp only [resetAfter, dif_neg hn, ReceiverRole.move]

/-- Pull a bond between two specified installed reset tiles back to one
typed port. No receiver-family or source-index witness is discarded. -/
theorem rtile_typed_contact (j : Fin 4) (r r' : Role) (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (rtile j r) (rtile j r') (turn j d)) :
    ∃ g : Port, typedFaces r d = some g ∧
      typedFaces r' d.opposite = some g := by
  obtain ⟨s, hp, hc⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hc' : rtile j r' (turn j d.opposite) = some s := by
    simpa only [← turn_opp] using hc
  cases hg : typedFaces r d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.rtile_none j r d hg] at hp
      cases hp
  | some g =>
      have ep : Tile.Construction.Frames.Frozen.label j (spell g) = s :=
        Option.some.inj
          ((Tile.Construction.Probe.Receivers.rtile_face j r d g hg).symm.trans hp)
      cases hg' : typedFaces r' d.opposite with
      | none =>
          rw [Tile.Construction.Probe.Receivers.rtile_none j r' d.opposite hg'] at hc'
          cases hc'
      | some g' =>
          have ec : Tile.Construction.Frames.Frozen.label j (spell g') = s :=
            Option.some.inj
              ((Tile.Construction.Probe.Receivers.rtile_face j r' d.opposite g' hg').symm.trans hc')
          have he : g' = g := Tile.Construction.Probe.TailSpellReflectReset.spell_injective
            (Tile.Construction.Frames.Frozen.label_injective j (ec.trans ep.symm))
          subst g'
          exact ⟨g, rfl, rfl⟩

theorem role_input_DR (r : Role) (g : Port)
    (hg : typedFaces r (Tile.Construction.Probe.ResetFaces.rIn r) = some g) :
    Tile.Construction.Probe.TailRouteReset.DR (Tile.Construction.Probe.ResetFaces.rIn r) g =
      some (typedFaces r) := by
  cases r with
  | serial q ph i =>
      change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i
        (Tile.Construction.Probe.TailRouteReset.inFace ph i) = some g at hg
      rw [Tile.Construction.Probe.TailRouteReset.serial_in] at hg
      have he : Tile.Construction.Probe.TailRouteReset.inPort q ph i = g := Option.some.inj hg
      change Tile.Construction.Probe.TailRouteReset.DR
          (Tile.Construction.Probe.TailRouteReset.inFace ph i) g =
        some (Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i)
      rw [← he]
      exact Tile.Construction.Probe.TailRouteReset.DR_in q ph i
  | fork q first =>
      cases first
      · change Tile.Construction.Prefix.ProbeResetLN.forkTile q false xp = some g at hg
        have he : Port.arrive q = g := by
          simpa [Tile.Construction.Prefix.ProbeResetLN.forkTile] using hg
        change Tile.Construction.Probe.TailRouteReset.DR xp g =
          some (Tile.Construction.Prefix.ProbeResetLN.forkTile q false)
        rw [← he]
        simp
            [Tile.Construction.Probe.TailRouteReset.DR,
            Tile.Construction.Probe.TailRouteReset.candR,
          Tile.Construction.Prefix.ProbeResetLN.forkTile]
      · change Tile.Construction.Prefix.ProbeResetLN.forkTile q true xp = some g at hg
        have he : Port.tailFork q = g := by
          simpa [Tile.Construction.Prefix.ProbeResetLN.forkTile] using hg
        change Tile.Construction.Probe.TailRouteReset.DR xp g =
          some (Tile.Construction.Prefix.ProbeResetLN.forkTile q true)
        rw [← he]
        simp
            [Tile.Construction.Probe.TailRouteReset.DR,
            Tile.Construction.Probe.TailRouteReset.candR,
          Tile.Construction.Prefix.ProbeResetLN.forkTile]
  | guard => cases hg

theorem serial_face_eq_out
    {q : Bool} {ph : Tile.Construction.Prefix.ProbeResetLN.Phase}
    {i : Fin (Tile.Construction.Prefix.ProbeResetLN.points ph).length}
    {d : Direction 3} {g : Port}
    (h : typedFaces (.serial q ph i) d = some g)
    (hn : d ≠ Tile.Construction.Probe.TailRouteReset.inFace ph i) :
    d = Tile.Construction.Probe.TailRouteReset.outFace ph i := by
  change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i d = some g at h
  rw [Tile.Construction.Probe.TailRouteReset.serial_eq] at h
  by_contra ho
  simp only [if_neg ho, if_neg hn] at h
  cases h

theorem fork_noninput_faces
    {q first : Bool} {d : Direction 3} {g : Port}
    (h : typedFaces (.fork q first) d = some g) (hn : d ≠ xp) :
    d = zm ∨ d = zp := by
  change Tile.Construction.Prefix.ProbeResetLN.forkTile q first d = some g at h
  by_cases hm : d = zm
  · exact Or.inl hm
  by_cases hp : d = zp
  · exact Or.inr hp
  simp only [Tile.Construction.Prefix.ProbeResetLN.forkTile, if_neg hn, if_neg hm, if_neg hp] at h
  cases h

/-- A conditional support lemma, instantiated below with the original Blk
and proved input/fork membership. It adds no source certificate. -/
theorem reset_unblocked_dir_unique
    (j : Fin 4) (v : Position 3) (B : List (Position 3)) (r : Role)
    (hin : nbr v (turn j (Tile.Construction.Probe.ResetFaces.rIn r)) ∈ B)
    (hfork : ∀ q first, r = .fork q first →
      nbr v (turn j zm) ∈ B ∨ nbr v (turn j zp) ∈ B)
    {d d' : Direction 3} {g g' : Port}
    (hd : typedFaces r d = some g) (hd' : typedFaces r d' = some g')
    (hfree : nbr v (turn j d) ∉ B)
    (hfree' : nbr v (turn j d') ∉ B) : d = d' := by
  have hdin : d ≠ Tile.Construction.Probe.ResetFaces.rIn r := by
    intro he
    apply hfree
    simpa only [he] using hin
  have hd'in : d' ≠ Tile.Construction.Probe.ResetFaces.rIn r := by
    intro he
    apply hfree'
    simpa only [he] using hin
  cases r with
  | serial q ph i =>
      exact (serial_face_eq_out hd hdin).trans
        (serial_face_eq_out hd' hd'in).symm
  | fork q first =>
      have hdposs := fork_noninput_faces hd hdin
      have hd'poss := fork_noninput_faces hd' hd'in
      rcases hfork q first rfl with hm | hp
      · have hdm : d ≠ zm := by
          intro he
          apply hfree
          simpa only [he] using hm
        have hd'm : d' ≠ zm := by
          intro he
          apply hfree'
          simpa only [he] using hm
        exact (hdposs.resolve_left hdm).trans (hd'poss.resolve_left hd'm).symm
      · have hdp : d ≠ zp := by
          intro he
          apply hfree
          simpa only [he] using hp
        have hd'p : d' ≠ zp := by
          intro he
          apply hfree'
          simpa only [he] using hp
        exact (hdposs.resolve_right hdp).trans (hd'poss.resolve_right hd'p).symm
  | guard => cases hd

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem resetSites_mem_Blk (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (q : Position 3) (hq : q ∈ resetSites c row) :
    q ∈ (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change q ∈ (needs hcode hseed (.receiver c (.reset row))).map Need.position
  unfold needs
  have hn : (⟨.cut, q⟩ : Need) ∈ receiverNeeds hcode hseed c (.reset row) := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact List.mem_map.mpr ⟨_, hn, rfl⟩

theorem reset_guide_mem (c : ReceiverContext code) (row : Fin c.height)
    (m : Nat) (hm : m ≤ (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length) :
    c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pos (-32*(m : Int)) 0 0) (pos 31 8 6))) ∈
        resetSites c row := by
  apply List.mem_map.mpr
  refine ⟨Position.translate (pos (-32*(m : Int)) 0 0) (pos 31 8 6), ?_, rfl⟩
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  refine List.mem_map.mpr ⟨(m : Int), ?_, rfl⟩
  change (m : Int) ∈ (List.range ((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds
      row.val).length + 1)).flatMap
    (fun a : Nat => [(a : Int)])
  exact List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), by simp⟩

theorem reset_head_stop_mem (c : ReceiverContext code) (row : Fin c.height) :
    c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate
        (pos (-32*((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int)) 0
            0)
        (pos (-1) 8 4))) ∈ resetSites c row := by
  unfold resetSites
  apply List.mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  apply List.mem_append_right
  exact List.mem_singleton_self _

theorem placed_nbr (c : ReceiverContext code) (v q : Position 3) (d : Direction 3) :
    nbr (c.place (Position.translate v q)) (turn c.turn d) =
      c.place (Position.translate v (nbr q d)) := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step
    (c.place (Position.translate v q)) = _
  rw [← Tile.Construction.Intake.Chain.place_step]
  exact congrArg c.place (Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate v q d)

theorem first_fork_upper_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) (pos 31 8 5)))
      (turn c.turn zp) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr]
  have hp : nbr (pos 31 8 5) zp =
      Position.translate (pos (-32*(0 : Int)) 0 0) (pos 31 8 6) := by decide
  rw [hp]
  exact resetSites_mem_Blk c row i _ (reset_guide_mem c row 0 (Nat.zero_le _))

theorem middle_fork_upper_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (m : Nat) (hm : m < (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate (pos (-32*(m : Int)) 0 0) (pos (-1) 8 5))))
      (turn c.turn zp) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr]
  have hp : nbr (Position.translate (pos (-32*(m : Int)) 0 0) (pos (-1) 8 5)) zp =
      Position.translate (pos (-32*((m+1 : Nat) : Int)) 0 0) (pos 31 8 6) := by
    rw [Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
        Tile.Construction.Prefix.ProbeTailRoutePt.nbr_zp]
    funext a
    fin_cases a <;> simp [Position.translate, pos] <;> ring
  rw [hp]
  exact resetSites_mem_Blk c row i _ (reset_guide_mem c row (m+1) (by omega))

theorem final_fork_lower_blocked (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    nbr (c.place (Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
      (Position.translate
        (pos (-32*((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int)) 0
            0)
        (pos (-1) 8 5)))) (turn c.turn zm) ∈
      (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
  rw [placed_nbr, Tile.Construction.Prefix.ProbeTailRoutePt.nbr_translate,
      Tile.Construction.Prefix.ProbeTailRoutePt.nbr_zm]
  exact resetSites_mem_Blk c row i _ (reset_head_stop_mem c row)

theorem return_mem {S : System 3 String} {side : Fin 4}
    {p : Tile.Construction.Prefix.Q6serGen.Parity}
    {first : Bool} {w : List Bool} {a : S.Placement}
    (ha : a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).passSchedule S first
        w) :
    ∃ k, k < w.length ∧ ∃ f : Bool, ∃ b : PhysicalMove 3 String,
      b ∈ Tile.Construction.Prefix.ProbeTailDrivers.colS side p f ∧
      a = Move.toPlacement S
        (translateMove ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k)
            b) := by
  induction w generalizing first with
  | nil =>
      change a ∈ [] at ha
      cases ha
  | cons bit w ih =>
      change a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).stationSchedule S first bit w.length ++
        (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).passSchedule S false w
            at ha
      rcases List.mem_append.mp ha with ha | ha
      · change a ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.colS side p first).map
          (translateMove ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin
              w.length))).map
            (Move.toPlacement S) at ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
        exact ⟨w.length, by simp, first, b, hb, rfl⟩
      · obtain ⟨k, hk, f, b, hb, he⟩ := ih (first := false) ha
        exact ⟨k, by simp only [List.length_cons]; omega, f, b, hb, he⟩

theorem tail_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS side
        p) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q first, r = .fork q first → a.1 = pos 31 8 5) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    refine ⟨Tile.Construction.Reset.TailHead.tailRole p j, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.tailRole]
    · intro q first h
      simp [Tile.Construction.Reset.TailHead.tailRole] at h
  · have hb' : b = Tile.Construction.Reset.TailHead.forkSourceMove p true :=
      List.mem_singleton.mp hb
    subst b
    refine ⟨Tile.Construction.Reset.TailHead.forkRole p true, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.forkRole]
    · intro q first h
      rfl

theorem col_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.colS side p
        first) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q f, r = .fork q f → a.1 = pos (-1) 8 5) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hlo | hwest
    · cases first with
      | false =>
          change b ∈ (List.finRange 47).map (Tile.Construction.Reset.LowerMiddle.sourceMove p)
              at hlo
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlo
          refine ⟨Tile.Construction.Reset.LowerMiddle.lowerMiddleRole p j, rfl, ?_, rfl, ?_⟩
          · simp [Tile.Construction.Reset.LowerMiddle.lowerMiddleRole]
          · intro q f h
            simp [Tile.Construction.Reset.LowerMiddle.lowerMiddleRole] at h
      | true =>
          change b ∈ (List.finRange 47).map (Tile.Construction.Reset.LowerFirst.sourceMove p) at hlo
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlo
          refine ⟨Tile.Construction.Reset.LowerFirst.lowerFirstRole p j, rfl, ?_, rfl, ?_⟩
          · simp [Tile.Construction.Reset.LowerFirst.lowerFirstRole]
          · intro q f h
            simp [Tile.Construction.Reset.LowerFirst.lowerFirstRole] at h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hwest
      refine ⟨Tile.Construction.Reset.West.westRole p j, rfl, ?_, rfl, ?_⟩
      · simp [Tile.Construction.Reset.West.westRole]
      · intro q f h
        simp [Tile.Construction.Reset.West.westRole] at h
  · have hb' : b = Tile.Construction.Reset.TailHead.forkSourceMove p false :=
      List.mem_singleton.mp hb
    subst b
    refine ⟨Tile.Construction.Reset.TailHead.forkRole p false, rfl, ?_, rfl, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.forkRole]
    · intro q f h
      rfl

theorem head_support (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat)
    {a : PhysicalMove 3 String} (ha : a ∈ Tile.Construction.Prefix.ProbeTailDrivers.headMovesS side
        p n) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧ a.2 = rtile (side + 2) r ∧
      (∀ q first, r ≠ .fork q first) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  refine ⟨Tile.Construction.Reset.TailHead.headRole p j, rfl, ?_, rfl, ?_⟩
  · simp [Tile.Construction.Reset.TailHead.headRole]
  · intro q first h
    simp [Tile.Construction.Reset.TailHead.headRole] at h

theorem reset_origin_of_suffix (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (n k : Nat) (hk : k ≤ n) :
    Position.translate (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.col (-(n : Int))))
      ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS side p).origin k) =
        pos (-32 * ((n-k : Nat) : Int)) 0 0 := by
  rw [Tile.Construction.Reset.ForwardChain.return_origin]
  funext a
  fin_cases a <;>
    simp [Position.translate, Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.col, pos,
      Nat.cast_sub hk] <;> ring

theorem translate_assoc' (u v w : Position 3) :
    Position.translate u (Position.translate v w) =
      Position.translate (Position.translate u v) w := by
  funext a
  simp only [Position.translate, Pi.add_apply]
  ring

/-- Actual resetScheduleAtS provenance, retaining the role and the actual
bounded residual-column origin used to prove fork blockers. -/
theorem reset_support (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
      ((c.resetMoves hcode hseed row).get i).2 = rtile c.turn r ∧
      (∀ q first, r = .fork q first →
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zm) ∈
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zp) ∈
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk) := by
  let S := simulator code hcode hseed
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  let n := (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  let a := (c.resetMoves hcode hseed row).get i
  have ha : a ∈ c.resetMoves hcode hseed row :=
    List.get_mem (c.resetMoves hcode hseed row) i
  rw [Tile.Construction.Intake.Parents.context_reset_eq] at ha
  change a ∈ (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS S c.side p n).map
    (Tile.Construction.Reset.ForwardChain.lanePlacement c v) at ha
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp ha
  change pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map
      (Move.toPlacement S) ++
    (Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS c.side p n).passSchedule S true
      (Tile.Construction.Probe.Reset.resetWord n) ++
    (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map (Move.toPlacement S)
        at hpl
  rcases List.mem_append.mp hpl with hleft | hhead
  · rcases List.mem_append.mp hleft with htail | hpass
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htail
      obtain ⟨r, hk, hg, htile, hfork⟩ := tail_support c.side p ht
      refine ⟨r, hk, hg, ?_, ?_⟩
      · change a.2 = _
        rw [← he]
        exact htile
      · intro q first hr
        have hp : a.1 = c.place (Position.translate v (pos 31 8 5)) := by
          rw [← he]
          change c.place (Position.translate v t.1) = _
          rw [hfork q first hr]
        right
        change nbr a.1 (turn c.turn zp) ∈ _
        rw [hp]
        exact first_fork_upper_blocked c row i
    · change pl ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).offset
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
            (-(n : Int))))).passSchedule S true
          (Tile.Construction.Probe.Reset.resetWord n) at hpass
      have hoff := Tile.Construction.Reset.ForwardChain.offset_passSchedule
        (S := S) (Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p)
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int))))
            true
        (Tile.Construction.Probe.Reset.resetWord n)
      rw [hoff] at hpass
      obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpass
      obtain ⟨k, hk, f, t, ht, rfl⟩ := return_mem hpl0
      have hkn : k ≤ n := by
        simp only [Tile.Construction.Probe.Reset.resetWord, List.length_replicate] at hk
        omega
      let m := n - k
      have hm : m ≤ n := Nat.sub_le n k
      obtain ⟨r, hkeep, hg, htile, hfork⟩ := col_support c.side p f ht
      refine ⟨r, hkeep, hg, ?_, ?_⟩
      · change a.2 = _
        rw [← he]
        exact htile
      · intro q first hr
        have hp : a.1 = c.place (Position.translate v
            (Position.translate (pos (-32 * (m : Int)) 0 0) (pos (-1) 8 5))) := by
          rw [← he]
          change c.place (Position.translate v
            (Position.translate (Tile.Construction.Chain.Chain.cellPos
                (Tile.Construction.Chain.Chain.col (-(n : Int))))
              (Position.translate ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side
                  p).origin k) t.1))) = _
          rw [hfork q first hr,
            translate_assoc' (Tile.Construction.Chain.Chain.cellPos
                (Tile.Construction.Chain.Chain.col (-(n : Int))))
              ((Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS c.side p).origin k),
            reset_origin_of_suffix c.side p n k hkn]
        by_cases hmn : m < n
        · right
          change nbr a.1 (turn c.turn zp) ∈ _
          rw [hp]
          exact middle_fork_upper_blocked c row i m hmn
        · have hmn' : m = n := by omega
          left
          change nbr a.1 (turn c.turn zm) ∈ _
          rw [hp, hmn']
          exact final_fork_lower_blocked c row i
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hhead
    obtain ⟨r, hk, hg, htile, hfork⟩ := head_support c.side p n ht
    refine ⟨r, hk, hg, ?_, ?_⟩
    · change a.2 = _
      rw [← he]
      exact htile
    · intro q first hr
      exact False.elim (hfork q first hr)

open Tile.Construction.Tower.PredCell Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Probe.ResetFaces (rIn)

theorem get_zero_of_head {α : Type} {l : List α} {a : α}
    (h : 0 < l.length) (hh : l.head? = some a) : l.get ⟨0, h⟩ = a := by
  cases l with
  | nil => simp only [List.length_nil, Nat.not_lt_zero] at h
  | cons b l =>
      have hba : b = a := Option.some.inj hh
      simpa only [List.get_eq_getElem, List.getElem_cons_zero] using hba

theorem reset_next_out (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length) :
    ∃ d : Direction 3,
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn d) =
        ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩).1 ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        ((c.resetMoves hcode hseed row).get i).2
        ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩).2 (turn c.turn d) := by
  have hc := (List.isChain_iff_getElem.mp
    (Tile.Construction.Reset.ForwardChain.context_reset_chain c row)) i.val hn
  have hc' : Tile.Construction.Intake.Chain.Link hcode hseed
      ((c.resetMoves hcode hseed row).get i)
      ((c.resetMoves hcode hseed row).get ⟨i.val + 1, hn⟩) := by
    simpa only [List.get_eq_getElem] using hc
  obtain ⟨back, hback, hpos⟩ := hc'
  let d := (turn c.turn).symm back.opposite
  have hd : turn c.turn d = back.opposite := by simp [d]
  refine ⟨d, ?_, ?_⟩
  · rw [hd]
    change nbr ((c.resetMoves hcode hseed row).get i).1 back.opposite = _
    rw [← hback]
    exact nbr_nbr_opposite _ back
  · rw [Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []] at hpos
    rw [hd]
    exact Tile.Construction.Select.InteriorLift.bond_flip _ _ back hpos

theorem reset_source_trace (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
      ((c.resetMoves hcode hseed row).get i).2 = rtile c.turn r ∧
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn (rIn r)) =
        (AuthSource.receiver c (.reset row i)).predCell ∧
      (∀ q first, r = .fork q first →
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zm) ∈
          (AuthSource.receiver c (.reset row i)).Blk ∨
        nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn zp) ∈
          (AuthSource.receiver c (.reset row i)).Blk) := by
  suffices H : ∀ k (hk : k < (c.resetMoves hcode hseed row).length),
      ∃ r : Role, keepReset r = true ∧ r ≠ .guard ∧
        ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).2 = rtile c.turn r ∧
        nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn (rIn r)) =
          (AuthSource.receiver c (.reset row ⟨k, hk⟩)).predCell ∧
        (∀ q first, r = .fork q first →
          nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn zm) ∈
            (AuthSource.receiver c (.reset row ⟨k, hk⟩)).Blk ∨
          nbr ((c.resetMoves hcode hseed row).get ⟨k, hk⟩).1 (turn c.turn zp) ∈
            (AuthSource.receiver c (.reset row ⟨k, hk⟩)).Blk) from H i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    let p := Tile.Construction.Probe.RowFrame.rowParity row.val
    let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
    have hfirst := get_zero_of_head hk (Tile.Construction.Intake.Parents.context_reset_head c row)
    refine ⟨Tile.Construction.Reset.TailHead.tailRole p 0, rfl, ?_, ?_, ?_, ?_⟩
    · simp [Tile.Construction.Reset.TailHead.tailRole]
    · rw [hfirst]
      rfl
    · have hin : rIn (Tile.Construction.Reset.TailHead.tailRole p 0) = ym := rfl
      have hp : (Tile.Construction.Intake.Parents.resetFirst c row.val).1 =
          c.place (Position.translate v (pos 31 2 0)) := by
        change c.place (Position.translate v
          (Tile.Construction.Reset.TailHead.tailSourceMove p 0).1) = _
        apply congrArg c.place
        apply congrArg (Position.translate v)
        funext a
        fin_cases a <;> rfl
      have hpred : (AuthSource.receiver c (.reset row ⟨0, hk⟩)).predCell =
          c.place (Position.translate v (pos 31 1 0)) := by
        change Tile.Construction.Tower.PredCell.receiverPred c (.reset row ⟨0, hk⟩) = _
        simp only [Tile.Construction.Tower.PredCell.receiverPred, Nat.lt_irrefl, ↓reduceDIte]
        rw [Tile.Construction.Tower.PredCell.lastCell,
            Tile.Construction.Intake.Parents.context_probe_last]
        rfl
      rw [hfirst, hin, hp, hpred, placed_nbr]
      have hstep : nbr (pos 31 2 0) ym = pos 31 1 0 := by
        funext a
        fin_cases a <;> rfl
      rw [hstep]
    · intro q first h
      cases h
  | succ k ih =>
    intro hk
    have hk0 : k < (c.resetMoves hcode hseed row).length := by omega
    let prev : Fin (c.resetMoves hcode hseed row).length := ⟨k, hk0⟩
    let here : Fin (c.resetMoves hcode hseed row).length := ⟨k + 1, hk⟩
    obtain ⟨r, hrk, hrng, hrt, hrin, _⟩ := ih hk0
    obtain ⟨r', hrk', hrng', hrt', hfork'⟩ := reset_support c row here
    obtain ⟨d, hstep, hpos⟩ := reset_next_out c row prev hk
    have hpos' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (rtile c.turn r) (rtile c.turn r') (turn c.turn d) := by
      rw [← hrt, ← hrt']
      exact hpos
    obtain ⟨g, hgd, hg'⟩ := rtile_typed_contact c.turn r r' d hpos'
    have hfree := reset_next_not_Blk c row prev hk
    have hd : d ≠ rIn r := by
      intro hd
      apply hfree
      rw [← hstep, hd, hrin]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.receiver c (.reset row prev))
    have hd' : d.opposite = rIn r' :=
      (Tile.Construction.Probe.ResetFaces.typed_contact hgd hg').resolve_left hd
    have hpred : (AuthSource.receiver c (.reset row here)).predCell =
        ((c.resetMoves hcode hseed row).get prev).1 := by
      change Tile.Construction.Tower.PredCell.receiverPred c (.reset row here) = _
      rw [Tile.Construction.Tower.PredCell.receiverPred,
          dif_pos (show 0 < here.val from by dsimp [here]; omega)]
      apply congrArg (fun j => ((c.resetMoves hcode hseed row).get j).1)
      apply Fin.ext
      simp [here, prev]
    refine ⟨r', hrk', hrng', hrt', ?_, hfork'⟩
    rw [← hd', turn_opp, hpred, ← hstep]
    exact nbr_nbr_opposite _ (turn c.turn d)

open Tile.Construction.Reset.ForwardChain (placedSourceMove laneMove resetPass)

open Tile.Construction.Intake.Chain (place_step)

/-- Exact suffix of the original driver. -/
theorem reset_head_suffix (c : ReceiverContext code) (row : Fin c.height) :
    ∃ pre : List (PhysicalMove 3 String),
      c.resetMoves hcode hseed row = pre ++ (List.finRange 51).map (headAt c row) := by
  let v := Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  let m := (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length
  rw [Tile.Construction.Intake.Parents.context_reset_eq]
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.map_map, List.append_assoc]
  change ∃ pre,
    (Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
      resetPass (hcode := hcode) (hseed := hseed) c v p m ++
      (Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p m).map (laneMove c v) =
        pre ++ (List.finRange 51).map (headAt c row)
  rw [Tile.Construction.Reset.ForwardChain.head_map_eq]
  refine ⟨(Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS c.side p).map (laneMove c v) ++
    resetPass (hcode := hcode) (hseed := hseed) c v p m, ?_⟩
  rfl

/-- The actual last parent and its actual predecessor are head50 and head49. -/
theorem reset_last_pair (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    0 < i.val ∧
      (c.resetMoves hcode hseed row).get i = headAt c row (50 : Fin 51) ∧
      (c.resetMoves hcode hseed row).get
        ⟨i.val - 1, by have := i.isLt; omega⟩ = headAt c row (49 : Fin 51) := by
  obtain ⟨pre, heq⟩ := reset_head_suffix (hcode := hcode) (hseed := hseed) c row
  have hlen : (c.resetMoves hcode hseed row).length = pre.length + 51 := by
    rw [heq, List.length_append, List.length_map, List.length_finRange]
  have hi : i.val = pre.length + 50 := by omega
  have hprev : i.val - 1 = pre.length + 49 := by omega
  have hget (k : Fin 51) :
      (c.resetMoves hcode hseed row)[pre.length + k.val]? = some (headAt c row k) := by
    rw [heq, List.getElem?_append_right (by omega)]
    rw [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa only [List.length_map, List.length_finRange] using
                                        k.isLt)]
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  refine ⟨by omega, ?_, ?_⟩
  · have h := hget (50 : Fin 51)
    change (c.resetMoves hcode hseed row)[pre.length + 50]? = _ at h
    rw [← hi, List.getElem?_eq_getElem i.isLt] at h
    exact Option.some.inj h
  · have h := hget (49 : Fin 51)
    change (c.resetMoves hcode hseed row)[pre.length + 49]? = _ at h
    rw [← hprev, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h

theorem head49_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (49 : Fin 51)).1 = pos (-1) 18 (-1) := by
  funext a
  fin_cases a <;> rfl

theorem head50_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1 = pos (-1) 18 0 := by
  funext a
  fin_cases a <;> rfl

/-- Evaluates the original final head role, not a stock catalogue. -/
theorem head50_faces_eq (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) =
      fun d => if d = zp then some (.launch (Tile.Construction.Reset.TailHead.parityBit p))
        else if d = zm then some (.edge (Tile.Construction.Reset.TailHead.parityBit p) .head 49)
        else none := by
  funext d
  rfl

theorem head50_face_cases (p : Tile.Construction.Prefix.Q6serGen.Parity) (d : Direction 3)
    (g : Port)
    (h : typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) d = some g) :
    d = zm ∨ (d = zp ∧ g = .launch (Tile.Construction.Reset.TailHead.parityBit p)) := by
  rw [head50_faces_eq] at h
  dsimp only at h
  split_ifs at h with hz hm
  · exact Or.inr ⟨hz, (Option.some.inj h).symm⟩
  · exact Or.inl hm

theorem head_launch_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    spell (.launch (Tile.Construction.Reset.TailHead.parityBit p)) =
      labelSpell (.north (.lo (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p.flip) .head
          3)) := by
  cases p <;> rfl

theorem head_at_back_site (c : ReceiverContext code) (row : Fin c.height) :
    nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zm) =
      (headAt c row (49 : Fin 51)).1 := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zm).step
    (c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (50 : Fin 51)).1)) =
    c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (49 : Fin 51)).1)
  rw [← place_step, head50_position, head49_position]
  apply congrArg c.place
  funext a
  fin_cases a
  · change (0 : Int) + (headOrigin c row 0 + (-1)) = headOrigin c row 0 + (-1)
    omega
  · change (0 : Int) + (headOrigin c row 1 + 18) = headOrigin c row 1 + 18
    omega
  · change (-1 : Int) + (headOrigin c row 2 + 0) = headOrigin c row 2 + (-1)
    omega

theorem head_at_next_site (c : ReceiverContext code) (row : Fin c.height) :
    nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zp) =
      (Tile.Construction.Intake.Parents.probeFirst c (row.val + 1)).1 := by
  rw [Tile.Construction.Intake.Parents.probe_first_succ]
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zp).step
    (c.place (Position.translate (headOrigin c row)
      (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
          row.val) (50 : Fin 51)).1)) =
    c.place (Position.translate (headOrigin c row) (pos (-1) 18 1))
  rw [← place_step, head50_position]
  apply congrArg c.place
  funext a
  fin_cases a
  · change (0 : Int) + (headOrigin c row 0 + (-1)) = headOrigin c row 0 + (-1)
    omega
  · change (0 : Int) + (headOrigin c row 1 + 18) = headOrigin c row 1 + 18
    omega
  · change (1 : Int) + (headOrigin c row 2 + 0) = headOrigin c row 2 + 1
    omega

theorem reset_terminal_predCell (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length) :
    (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).predCell =
      (headAt c row (49 : Fin 51)).1 := by
  have pair := reset_last_pair c row i last
  change Tile.Construction.Tower.PredCell.receiverPred c (.reset row i) = _
  rw [Tile.Construction.Tower.PredCell.receiverPred, dif_pos pair.1]
  exact congrArg Prod.fst pair.2.2

/-- Terminal placed contact, including its occupied physical input. -/
theorem reset_terminal_source_contact (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (last : i.val + 1 = (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 t e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, t) := by
  let p := Tile.Construction.Probe.RowFrame.rowParity row.val
  have pair := reset_last_pair c row i last
  rw [pair.2.1] at hpos ⊢
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (rtile c.turn (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51))) t e at hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  cases hg : typedFaces (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) d with
  | none =>
      rw [Tile.Construction.Probe.Receivers.rtile_none c.turn _ d hg] at parentFace
      cases parentFace
  | some g =>
      rw [Tile.Construction.Probe.Receivers.rtile_face c.turn _ d g hg] at parentFace
      cases parentFace
      rcases head50_face_cases p d g hg with hin | ⟨hout, hg'⟩
      · left
        rw [hin, head_at_back_site, ← reset_terminal_predCell c row i last]
        exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
      · subst d
        subst g
        have parentLaunch := Tile.Construction.Probe.Receivers.rtile_face c.turn
          (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) zp
          (.launch (Tile.Construction.Reset.TailHead.parityBit p)) hg
        rw [head_launch_spell] at parentLaunch childFace
        have childLaunch := childFace
        rw [← turn_opp] at childLaunch
        have hk : Tile.Construction.FrameZero.Probe.keepReset
            (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) = true := rfl
        have exactTile := star_head_launch_receiver c.turn
            (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p.flip)
          (rtile c.turn (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)))
          (Tile.Construction.Probe.Receivers.rtile_mem_U5 c.turn hk)
          (turn c.turn zp) parentLaunch t ht childLaunch
        change t = Tile.Construction.Prefix.ProbeTailDrivers.luS c.side p.flip .head at exactTile
        right
        rw [resetAfter_move_probe c row i last, probe_first_get]
        change Tile.Construction.Intake.Parents.probeFirst c (row.val + 1) =
          (nbr (headAt c row (50 : Fin 51)).1 (turn c.turn zp), t)
        apply Prod.ext
        · exact (head_at_next_site c row).symm
        · rw [Tile.Construction.Intake.Parents.probe_first_succ]
          exact exactTile.symm

/-- Every positive contact at an original internal reset occurrence is
blocked or is exactly the original next placed full node. -/
theorem reset_interior_source_contact
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (hn : i.val + 1 < (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 x e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, x) := by
  obtain ⟨r, hk, hng, htile, hin, hfork⟩ := reset_source_trace c row i
  obtain ⟨r', hk', hng', htile', _⟩ := reset_support c row ⟨i.val + 1, hn⟩
  obtain ⟨dN, hstep, hbond⟩ := reset_next_out c row i hn
  have hbond' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (rtile c.turn r) (rtile c.turn r') (turn c.turn dN) := by
    rw [← htile, ← htile']
    exact hbond
  obtain ⟨gN, hcurN, hchildN⟩ :=
    rtile_typed_contact c.turn r r' dN hbond'
  have hfreeN := reset_next_not_Blk c row i hn
  have hinMem :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn (rIn r)) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
    rw [hin]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk _
  have hfreeDirN :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn dN) ∉
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk := by
    rw [hstep]
    exact hfreeN
  have hnotInN : dN ≠ rIn r := by
    intro he
    apply hfreeDirN
    simpa only [he] using hinMem
  have hNin : dN.opposite = rIn r' :=
    (Tile.Construction.Probe.ResetFaces.typed_contact hcurN hchildN).resolve_left hnotInN
  have hdecode : Tile.Construction.Probe.TailRouteReset.DR dN.opposite gN =
      some (typedFaces r') := by
    rw [hNin]
    exact role_input_DR r' gN (by simpa only [hNin] using hchildN)
  obtain ⟨d, rfl⟩ : ∃ d, e = turn c.turn d :=
    ⟨(turn c.turn).symm e, by simp⟩
  by_cases hblocked :
      nbr ((c.resetMoves hcode hseed row).get i).1 (turn c.turn d) ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk
  · exact Or.inl hblocked
  · rw [htile] at hpos
    obtain ⟨s, hparent, hchild⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
    cases hd : typedFaces r d with
    | none =>
        rw [Tile.Construction.Probe.Receivers.rtile_none c.turn r d hd] at hparent
        cases hparent
    | some g =>
        have hdd : d = dN := reset_unblocked_dir_unique c.turn
          ((c.resetMoves hcode hseed row).get i).1
          (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk
          r hinMem hfork hd hcurN hblocked hfreeDirN
        subst d
        have hprod := Tile.Construction.Probe.Receivers.rtile_face c.turn r dN gN hcurN
        have hs : s = Tile.Construction.Frames.Frozen.label c.turn (spell gN) :=
          Option.some.inj (hparent.symm.trans hprod)
        subst s
        have hface : x (turn c.turn dN.opposite) =
            some (Tile.Construction.Frames.Frozen.label c.turn (spell gN)) := by
          simpa only [← turn_opp] using hchild
        have exactTile := star_reset_decoded_receiver c.turn gN
          (rtile c.turn r) (Tile.Construction.Probe.Receivers.rtile_mem_U5 c.turn hk)
          (turn c.turn dN) hprod dN.opposite r' hdecode x hx hface
        right
        rw [resetAfter_move_next c row i hn]
        exact Prod.ext hstep.symm (htile'.trans exactTile.symm)

/-- Closed source contact for this parent-role slice. Both branches use
the original bounded selector; no trace or contact premise remains. -/
theorem reset_source_contact_proof
    (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 x e) :
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, x) := by
  by_cases hn : i.val + 1 < (c.resetMoves hcode hseed row).length
  · exact reset_interior_source_contact c row i hn e x hx hpos
  · have last : i.val + 1 = (c.resetMoves hcode hseed row).length := by
      have := i.isLt
      omega
    exact reset_terminal_source_contact c row i last e x hx hpos

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Reset.Registration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Reset in
open Tile.Construction.Reset.Registration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn) in
open Tile.Construction.Passes.Driver in
open Tile.Construction.FrameZero.Probe (keepReset) in
open Tile.Construction.Prefix.ProbeReader (Label labelSpell rawTile) in
open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces faces spell) in
open Tile.Construction.Probe.Receivers (stile rtile) in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Tower.PredCell in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Probe.ResetFaces (rIn) in
open Tile.Construction.Reset.ForwardChain (placedSourceMove laneMove resetPass) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length)
    (e : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      ((c.resetMoves hcode hseed row).get i).2 x e),
    nbr ((c.resetMoves hcode hseed row).get i).1 e ∈
        (AuthSource.receiver c (.reset row i) : AuthSource code hcode hseed).Blk ∨
      (resetAfter c row i).move =
        (nbr ((c.resetMoves hcode hseed row).get i).1 e, x) :=
  @Tile.Construction.Reset.Registration.reset_source_contact_proof
end
