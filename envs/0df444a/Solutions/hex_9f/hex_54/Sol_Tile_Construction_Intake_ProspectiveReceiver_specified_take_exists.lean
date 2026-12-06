-- Prove2me | solution 1 for Tile.Construction.Intake.ProspectiveReceiver.specified_take_exists
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T23:27:56.604387+00:00
-- url     : https://prove2.me/submissions/7e1a5e2e-a786-4909-8903-b3154837ab4e

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_c9.hex_fd.Def_Tile_Construction_Select_Take
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Theorems.hex_eb.hex_20.Thm_Tile_Construction_Progress_CaseEntrySf_take_decodes_exact
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Init.Data.Nat.Basic
import Init.Data.Repr
import Mathlib.Tactic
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.WF
import Lean.Elab.DocString.Builtin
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
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic.NormNum.Result
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.IntervalCases
import Batteries.Data.Fin.Lemmas
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Util
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Mathlib.Tactic.Tauto
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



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

-- source: Tile.Construction.Encoding.SideEncoder
section

set_option autoImplicit false

namespace Tile.Construction.Encoding.SideEncoder

open ATAM Geometry Simulation

variable {targetDim : ℕ}

variable (code : CanonicalTargetCode targetDim)

/-- The decoded inventory is exactly the image of the index enumeration. -/
theorem mem_tileFinset_iff (t : TargetTile code) :
    t ∈ code.tileFinset ↔ ∃ j : Fin code.tiles.length, tileAt code j = t := by
  simp only [CanonicalTargetCode.tileFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨tc, htc, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htc
    exact ⟨⟨i, hi⟩, congrArg code.decodeTile hget⟩
  · rintro ⟨j, rfl⟩
    exact ⟨code.tiles[(j : ℕ)]'j.isLt, List.getElem_mem j.isLt, rfl⟩

/-- Every enumerated index decodes into the inventory. -/
theorem tileAt_mem_tileFinset (j : Fin code.tiles.length) :
    tileAt code j ∈ code.tileFinset :=
  (mem_tileFinset_iff code (tileAt code j)).mpr ⟨j, rfl⟩

variable (hcode : code.Valid) (t' : TargetTile code) (e : Direction targetDim)

/-- `Binds` is by definition the positive-bond condition. -/
theorem binds_iff (t : TargetTile code) :
    Binds code hcode t' e t ↔
      0 < bondStrength (code.system hcode).glue.interactionLaw t t' e :=
  Iff.rfl

/-- Raw membership in the binding set. -/
theorem mem_bindingSet (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ code.tileFinset ∧ Binds code hcode t' e t := by
  simp only [bindingSet, Finset.mem_filter]

/-- Membership in the binding set, in exactly the shape of the
`SupertileSemantics.bindingSet_spec` field. -/
theorem mem_bindingSet_iff (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ (code.system hcode).tileSet ∧
        0 < bondStrength (code.system hcode).glue.interactionLaw t t' e := by
  simp only [mem_bindingSet, CanonicalTargetCode.system_tileSet, binds_iff]

/-- `n` marks exactly the non-binders. -/
theorem markAt_eq_n_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.n ↔
      ¬ Binds code hcode t' e (tileAt code j) := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- `f` marks exactly a binder with no later binder. -/
theorem markAt_eq_f_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.f ↔
      Binds code hcode t' e (tileAt code j) ∧ ¬ LaterBinds code hcode t' e j := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

/-- The `f` entry, if any, sits at the last binding index. -/
theorem f_is_last (j : Fin code.tiles.length)
    (hj : markAt code hcode t' e j = Mark.f) (k : Fin code.tiles.length)
    (hk : Binds code hcode t' e (tileAt code k)) : k ≤ j := by
  rw [markAt_eq_f_iff] at hj
  by_contra h
  exact hj.2 ⟨k, not_le.mp h, hk⟩

end Tile.Construction.Encoding.SideEncoder



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem count_live_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by simp [flagSyms, count_live_flagSyms L em t (i + 1) ms]

theorem count_live_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  simp only [segSyms, List.count_cons, count_live_flagSyms]
  by_cases h : live = some (r, s) <;> simp [h]

theorem count_live_segsOf (c : Content) (a : ℕ) (sd : Fin 4) (em t : Option ℕ) (r : ℕ) :
    (segsOf c (some (a, sd)) em t r).count (Sym.SEG true) = if a = r then 1 else 0 := by
  simp only [segsOf, List.count_append, count_live_segSyms, Option.some.injEq, Prod.mk.injEq]
  by_cases h : a = r
  · subst h; fin_cases sd <;> simp
  · simp [h]

theorem count_live_recsFrom (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) : ∀ (k r : ℕ),
    (recsFrom c mk r k).count (Sym.SEG true) = if r ≤ a ∧ a < r + k then 1 else 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.count_append, List.count_cons, hlive,
        count_live_segsOf, count_live_recsFrom c mk a sd hlive k (r + 1)]
      by_cases h1 : a = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
        · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
        · have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
          first
            | (simp only [if_neg h2, if_neg h3]; simp [h1]; done)
            | (rw [if_neg h2, if_neg h3]; simp [h1]; done)
            | (simp [h1, h2, h3]; done)

theorem count_live_plain (l : List Sym) (h : ∀ x ∈ l, Plain x) : l.count (Sym.SEG true) = 0 :=
  List.count_eq_zero.mpr fun hx => by simpa [Plain] using h _ hx

/-- **Exactly one `LIVE`** in any laid-out word whose LIVE mark is on a real
record (ROUND3 D-l). -/
theorem render_count_live (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) (ha1 : 1 ≤ a) (han : a ≤ c.n) :
    (render c mk).count (Sym.SEG true) = 1 := by
  simp only [render, List.count_append, List.count_cons,
    count_live_plain _ (plain_preSyms c mk), count_live_plain _ (plain_postSyms c),
    count_live_recsFrom c mk a sd hlive c.n 1]
  simp [show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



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

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SiteIndex
section

set_option autoImplicit false

namespace Tile.Construction.Select.SiteIndex

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem recsFrom_split (c : Content) (mk : Marks) :
    ∀ (k a l : ℕ), recsFrom c mk a (k + l) = recsFrom c mk a k ++ recsFrom c mk (a + k) l
  | 0, a, l => by simp [recsFrom]
  | k + 1, a, l => by
      rw [show k + 1 + l = (k + l) + 1 by omega, recsFrom, recsFrom_split c mk k (a + 1) l,
        recsFrom]
      simp [show a + 1 + k = a + (k + 1) by omega]

end Tile.Construction.Select.SiteIndex



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

/-- A serial chain stays serial under `take`. -/
theorem Serial.take {l : List Move} (h : Serial l) (k : Nat) : Serial (l.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact h i (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

section Root

variable (root : Root)

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Model.WordCodec
section

set_option autoImplicit false

namespace Tile.Construction.Model.WordCodec

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Model.ServiceInstallLayout (Payload incoming destination receivingSide opp sideStep)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Select.Payload (Encodes)

open Tile.Construction.Select.CarriedWordSelection (recTile side4)

open Tile.Construction.Encoding.SideEncoder (TargetTile tileAt Binds)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

theorem tileOfId_eq_getElem (i : ℕ) (hi : i < code.tiles.length) :
    code.tileOfId i = (code.tiles.map code.decodeTile)[i]'(by simpa using hi) := by
  simp only [CanonicalTargetCode.tileOfId, List.getElem_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

include hcode in
theorem tileIdx_tileOfId (i : ℕ) (hi : i < code.tiles.length) :
    tileIdx code (code.tileOfId i) = i := by
  rw [tileIdx, tileOfId_eq_getElem code i hi]
  exact List.Nodup.idxOf_getElem hcode.tiles_nodup _ _

theorem tileOfId_tileIdx {t : TileType 2 (GluePort code.Label)} (ht : t ∈ code.tileFinset) :
    tileIdx code t < code.tiles.length ∧ code.tileOfId (tileIdx code t) = t := by
  have hm : t ∈ code.tiles.map code.decodeTile := by
    simpa [CanonicalTargetCode.tileFinset] using ht
  have hlt : tileIdx code t < (code.tiles.map code.decodeTile).length :=
      List.idxOf_lt_length_iff.mpr hm
  rw [List.length_map] at hlt
  refine ⟨hlt, ?_⟩
  rw [tileOfId_eq_getElem code _ hlt]
  exact List.getElem_idxOf _

variable (n : ℕ) (hn : code.tiles.length = n)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render pfxPass pfxMarks pfx_pass)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Model.ServiceInstallLayout (exitSide slotSite)

open Tile.Construction.Passes.Out.CarriedWord (outSide)

/-- **The installed tables write the exit side**: with `T.side = -w`, OUT's segment for
slot `j` is `exitSide w j` for every winner (ROUND3 `ρ_d(k)`). -/
theorem outSide_neg_exit (w : Side) (j : Fin 3) :
    outSide (-w) (Tile.Construction.Chain.RetentionCommit.faceIdx (slotSite j)).val =
        exitSide w j := by
  fin_cases w <;> fin_cases j <;> decide

end Tile.Construction.Model.WordCodec



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.Take
section

set_option autoImplicit false

namespace Tile.Construction.Select.Take

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_cbSyms len_recsFrom recsFrom_split len_segSyms)

theorem guarded_postSyms (c : Content) : Guarded (postSyms c) := by
  unfold postSyms
  refine .skip _ _ trivial ?_
  induction c.probe with
  | nil => exact .skip _ _ trivial (.skip _ _ trivial .nil)
  | cons b l ih => exact .skip _ _ trivial ih

/-- The LIVE segment of a rendered word, with the bit length of everything before its
`SEG` and a guarded remainder. -/
theorem render_live_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) :
    ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
      (bits A).length + 6 =
        126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
      Guarded R := by
  have hl : ∀ s', (bits (segSyms c mk.live mk.em mk.t p s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf p s' hp.1 hp.2]
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p)) := by
    have h1 := recsFrom_split c mk (p - 1) 1 (c.n - p + 1)
    rw [show p - 1 + (c.n - p + 1) = c.n by omega, show 1 + (p - 1) = p by omega] at h1
    rw [h1, recsFrom]
  have hseg : segSyms c mk.live mk.em mk.t p s =
      Sym.SEG true :: flagSyms true mk.em mk.t 0 (c.tab p s) := by
    simp [segSyms, hlive]
  have hrest : Guarded (recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) := by
    cases hk : c.n - p with
    | zero => simpa [recsFrom] using guarded_postSyms c
    | succ k => simp only [recsFrom, recSyms, List.cons_append, List.append_assoc]; exact .kill _ _
                    trivial
  have key : ∀ X Y : List Sym,
      segsOf c mk.live mk.em mk.t p = X ++ segSyms c mk.live mk.em mk.t p s ++ Y →
      (bits X).length = s.val * (6 + 6 * c.n) →
      Guarded (Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) →
      ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
        (bits A).length + 6 =
          126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
        Guarded R := by
    intro X Y hXY hX hY
    refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
        recsFrom c mk 1 (p - 1) ++ [Sym.B (decide (mk.bstar = some p))
            (decide (mk.bdag = some p))] ++
        X, Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c, ?_, ?_, hY⟩
    · rw [render, hsplit, recSyms, hXY, hseg]
      simp [List.append_assoc]
    · simp only [bits_append, List.length_append, hX,
        len_recsFrom c hwf mk (p - 1) 1 le_rfl (by omega), preSyms,
        len_cbSyms mk.sstar w 0 c.cb hw, hcb]
      simp [bits, encF, enc]
      ring
  fin_cases s
  · refine key [] (segSyms c mk.live mk.em mk.t p 1 ++ segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0) (segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp [hl]) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1)
      (segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1 ++
      segSyms c mk.live mk.em mk.t p 2) [] (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simpa using hrest

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Take



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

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

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (effectPath_split evenCode prefixEffectFact_even)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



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

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem step_zm : zm.step = pos 0 0 (-1) := by
  funext i; fin_cases i <;> simp [Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

theorem frame_sLink_j (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile j ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile j tb) := by
  subst hj; exact frame_sLink f pa pb ta tb e hpos l hb ha

theorem kLink_sLink (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (O : Position 3)
    (φ : ℕ × List Sel → String)
    (ev : Kind → TileType 3 (GluePort String)) (hev : ∀ κ q, ev κ q = (κ.face q).map φ)
    {x y : Slot} (h : KLink x y) :
    SLink (f.place (Position.translate O x.1), Tile.Construction.Frames.Frozen.tile j (ev x.2.1))
      (f.place (Position.translate O y.1), Tile.Construction.Frames.Frozen.tile j (ev y.2.1)) := by
  subst hj
  obtain ⟨o, hpos, F, hx, hy⟩ := h
  refine frame_sLink f _ _ _ _ o.opposite ?_ (φ F) ?_ ?_
  · rw [← hpos]
    simp only [nbr, Position.translate, Direction.step_opposite]
    abel
  · rw [hev, hy]; rfl
  · rw [hev, Direction.opposite_opposite, hx]; rfl

theorem spell_tile (side : Fin 4) (odd : Bool) (r : Row) (κ : Kind) (q : Direction 3) :
    GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).tile κ r) q =
      (κ.face q).map fun F => Tile.Construction.Family.SelectSpelling.spell side
        (odd, (F.1, F.2.map (evalSel (cbpData side odd).keyOf r))) := by
  rw [GlueLift.liftTile_apply, Data.tile_apply, Option.map_map]; rfl

theorem serial_map (g : Slot → Move) (l : List Slot) (hc : KChain l)
    (hg : ∀ x y, KLink x y → SLink (g x) (g y)) : Serial (l.map g) := by
  intro i h
  simp only [List.getElem_map]
  exact hg _ _ (kchain_get l hc i (by simpa using h))

/-- **(a) Every CBP station is a serial chain.** -/
theorem station_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row) :
    Serial (stationMoves side odd f L c r) :=
  serial_map _ _ ((cbp_good side odd).chain r.b r.bp)
    (fun _ _ h => kLink_sLink f _ hf _ _ _ (spell_tile side odd r) h)

theorem map_last {α β : Type} (g : α → β) (l : List α) (x : α) (hx : l.getLast? = some x)
    (h : 0 < (l.map g).length) : (l.map g)[(l.map g).length - 1]'(by omega) = g x := by
  have hl : (l.map g).getLast? = some (g x) := by rw [List.getLast?_map, hx]; rfl
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  exact Option.some.inj hl

theorem map_head {α β : Type} (g : α → β) (l : List α) (y : α) (hy : l.head? = some y)
    (h : 0 < (l.map g).length) : (l.map g)[0]'h = g y := by
  cases l with
  | nil => exact absurd hy (by simp)
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy; rfl

theorem station_last (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (x : Slot) (hx : ((cbpData side odd).slots r.b r.bp).getLast? = some x)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega) =
      (f.place (Position.translate (cbpStationOrigin side odd L c) x.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile x.2.1 r))) :=
  map_last _ _ x hx h₁

theorem station_head (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (y : Slot) (hy : ((cbpData side odd).slots r.b r.bp).head? = some y)
    (h₂ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[0]'h₂ =
      (f.place (Position.translate (cbpStationOrigin side odd L c) y.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile y.2.1 r))) :=
  map_head _ _ y hy h₂

/-- **(b) Column seam**: the fork of column `c` links the launch of column `c+1`, for every
row `r'` read from the target `r.t`. -/
theorem column_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat)
        (hc : c + 1 < L) (r r' : Row)
    (hs : r'.s = r.t) (h₁ : 0 < (stationMoves side odd f L c r).length)
    (h₂ : 0 < (stationMoves side odd f L (c + 1) r').length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      ((stationMoves side odd f L (c + 1) r')[0]'h₂) := by
  obtain ⟨x, hxl, hx1, hxzp, -⟩ := (cbp_good side odd).last r.b r.bp
  obtain ⟨y, hyh, hy1, hyzm⟩ := (cbp_good side odd).head r'.b r'.bp
  rw [station_last side odd f L c r x hxl h₁, station_head side odd f L (c + 1) r' y hyh h₂]
  refine frame_sLink_j f _ hf _ _ _ _ zm ?_
    (Tile.Construction.Family.SelectSpelling.spell side
        (odd, ((cbpData side odd).launchClass, [r.t]))) ?_ ?_
  · rw [hx1, hy1, Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L c (by omega),
      Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L (c + 1) hc, step_zm]
    simp only [Position.translate, tpos, pos_add]
    apply pos_ext <;> push_cast <;> ring
  · rw [spell_tile, hyzm]; simp [evalSel, hs]
  · rw [spell_tile, show zm.opposite = zp from rfl, hxzp]; simp [evalSel]

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Take.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

theorem flagSyms_append (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms₁ ms₂ : List Mark),
      flagSyms L em t i (ms₁ ++ ms₂) = flagSyms L em t i ms₁ ++ flagSyms L em t (i + ms₁.length) ms₂
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms₁, ms₂ => by
      simp only [List.cons_append, flagSyms, List.length_cons]
      rw [flagSyms_append L em t (i + 1) ms₁ ms₂,
        show i + 1 + ms₁.length = i + (ms₁.length + 1) by omega]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Take.Sites



end

-- source: Tile.Construction.Select.PrefixStations
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixStations

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- An even read-zero row has a slot 8. -/
theorem slot_eight_lt (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false) :
    8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).length := by
  subst hodd; subst hb
  exact (List.getElem?_eq_some_iff.mp (Tile.Construction.Native.SelectClassifier.even_commit_getElem
      side bp)).1

theorem bindingSite_lt {n p : Nat} (hp : 1 ≤ p ∧ p ≤ n) (s : Fin 4) {j : Nat} (hj : j < n) :
    bindingSite n p s j < Tile.Construction.Select.Sites.siteCount n := by
  unfold bindingSite Tile.Construction.Select.Sites.siteCount
  have hs := s.isLt
  have hp1 : p - 1 + 1 ≤ n := by omega
  nlinarith

theorem bindingSite_mod {n p : Nat} (s : Fin 4) {j : Nat} (hj : j < n) :
    bindingSite n p s j % n = j := by
  unfold bindingSite
  rw [show 4 * n * (p - 1) + n * s.val + j = j + n * (4 * (p - 1) + s.val) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **Binding-set candidate theorem**: every tile of the code is the positional
candidate, on every decoder side, of its site in the LIVE record `p`, segment `s`. -/
theorem cand_bindingSite {p : Nat} (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (d : Fin 4) (j : Fin code.tiles.length) :
    Tile.Construction.Select.Sites.cand code code.tiles.length d
        (bindingSite code.tiles.length p s j.val) =
      some (Tile.Construction.Encoding.SideEncoder.tileAt code j) := by
  unfold Tile.Construction.Select.Sites.cand
  rw [if_pos (bindingSite_lt hp s j.isLt), bindingSite_mod s j.isLt,
    List.getElem?_eq_getElem j.isLt]
  rfl

/-- Every tile of the binding set of the LIVE record is a positional candidate of an
in-range site. -/
theorem exists_site_of_mem_bindingSet {p : Nat} (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (s : Fin 4) (d : Fin 4) {t : TileType 2 (GluePort code.Label)}
    (ht : t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
        hp)
      (Tile.Construction.Select.CarriedWordSelection.segDir s)) :
    ∃ j : Fin code.tiles.length,
      Tile.Construction.Encoding.SideEncoder.tileAt code j = t ∧
      bindingSite code.tiles.length p s j.val < Tile.Construction.Select.Sites.siteCount
          code.tiles.length ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length d
          (bindingSite code.tiles.length p s j.val) =
        some t := by
  have hmem := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ t).mp ht).1
  obtain ⟨j, rfl⟩ := (Tile.Construction.Encoding.SideEncoder.mem_tileFinset_iff code _).mp hmem
  exact ⟨j, rfl, bindingSite_lt hp s j.isLt, cand_bindingSite hp s d j⟩

end

end Tile.Construction.Select.PrefixStations



end

-- source: Tile.Construction.Select.TakeRealized
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeRealized

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

theorem phRun_prefix : ∀ (p : Ph) (u v : List Sym), PhRun p (u ++ v) → PhRun p u
  | _, [], _, _ => trivial
  | p, s :: u, v, h => ⟨h.1, phRun_prefix _ u v h.2⟩

theorem FRun.append {q₁ q₂ q₃ : SState} {l₁ l₂ : List Sym} {o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : FRun q₁ l₁ o₁ e₁ q₂) (h₂ : FRun q₂ l₂ o₂ e₂ q₃) :
    FRun q₁ (l₁ ++ l₂) (o₁ ++ o₂) (e₁ ++ e₂) q₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .cons q s (rest ++ l₂) a s' q₁ (out ++ o₂) (events ++ e₂) q₃ step (ih h₂)

/-- One actual step is also a step of the signature representative. -/
theorem canon_step_of {q : SState} {s : Sym} {a : Act} {s' : Sym} {q₁ : SState}
    (h : selectStep (fun _ => a) q s = some (s', q₁)) :
    ∃ r, selectStep (fun _ => a) (canon (sig q)) s = some (s', r) ∧ sig r = sig q₁ := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z, r⟩, hr, he⟩ := Option.map_eq_some_iff.mp hh.symm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hsig⟩ := he
  exact ⟨r, hr, hsig⟩

/-- **Forward realization of a semantic run** by the installed option table. -/
theorem effect_of_frun (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ {q : SState} {l : List Sym} {out events : List Bool} {q' : SState},
      FRun q l out events q' →
      ∀ (p : Ph) (c : Nat), (∀ x ∈ l, x ∈ selAlphabetF) → PhRun p l →
        lookupCode ct (p, sig q) = some c →
        ∃ t, EffectPath D namedTakeB c (l.flatMap encF) out events t ∧
          lookupCode ct (l.foldl phStep p, sig q') = some t := by
  intro q l out events q' h
  induction h with
  | nil q =>
    intro p c _ _ hc
    exact ⟨c, .nil c, hc⟩
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    intro p c halpha hph hc
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    obtain ⟨r, hr, hsig⟩ := canon_step_of step
    obtain ⟨u, hpath, hcode⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph.1
      (encF s).length le_rfl a s' r hr
    have hlen := Tile.Construction.Take.PrimeRecognition.step_encoding_length q s s' a q₁ step
    have hout : (encF s').take (encF s).length = encF s' := by rw [← hlen, List.take_length]
    rw [List.take_length, hout] at hpath
    have hnext : lookupCode ct (phStep p s, sig q₁) = some u := by
      rw [← hsig]; exact hcode rfl
    obtain ⟨t, hpath₂, hcode₂⟩ := ih (phStep p s) u
      (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
    refine ⟨t, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact hpath.append hpath₂
    · simpa only [List.foldl_cons] using hcode₂

/-- **Forward realization of a TAKE cut** at the fifth bit of a symbol. -/
theorem effect_of_cut (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) {q : SState} {s : Sym} {a : Act} {s' : Sym}
    {q₁ : SState} (step : selectStep (fun _ => a) q s = some (s', q₁)) (p : Ph) (c : Nat)
    (hs : s ∈ selAlphabetF) (hph : phStep p s ≠ phBad) (h5 : 5 ≤ (encF s).length)
    (hc : lookupCode ct (p, sig q) = some c) :
    ∃ t, EffectPath D namedTakeB c ((encF s).take 5) ((encF s').take 5)
      (expectedEvents (sig q) s a 5) t := by
  obtain ⟨r, hr, -⟩ := canon_step_of step
  obtain ⟨u, hpath, -⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph
    5 h5 a s' r hr
  exact ⟨u, hpath⟩

/-- Before the LIVE segment SELECT is not live: every symbol passes unchanged under SKIP,
and the taken register is kept. -/
theorem frun_dead : ∀ (A : List Sym), (∀ x ∈ A, x ≠ Sym.SEG true) →
    ∀ q : SState, q.live = false →
      ∃ out events q', FRun q A out events q' ∧ q'.live = false ∧ q'.taken = q.taken
  | [], _, q, hq => ⟨[], [], q, .nil q, hq, rfl⟩
  | x :: A, hA, q, hq => by
    have hx : x ≠ Sym.SEG true := hA x List.mem_cons_self
    have hA' : ∀ y ∈ A, y ≠ Sym.SEG true := fun y hy => hA y (List.mem_cons_of_mem x hy)
    have key : ∃ x' q₁, selectStep (fun _ => Act.skip) q x = some (x', q₁) ∧
        q₁.live = false ∧ q₁.taken = q.taken := by
      cases x with
      | B star dag => exact ⟨_, _, rfl, rfl, rfl⟩
      | SEG l =>
        cases l with
        | false => exact ⟨_, _, rfl, rfl, rfl⟩
        | true => exact absurd rfl hx
      | flag m e t => exact ⟨Sym.flag m e t, q, by simp [selectStep, hq], hq, rfl⟩
      | D b => exact ⟨_, _, rfl, hq, rfl⟩
      | cnt b a => exact ⟨_, _, rfl, hq, rfl⟩
      | S b => exact ⟨_, _, rfl, hq, rfl⟩
      | P b => exact ⟨_, _, rfl, hq, rfl⟩
      | E => exact ⟨_, _, rfl, hq, rfl⟩
    obtain ⟨x', q₁, hstep, hl, ht⟩ := key
    obtain ⟨out, events, q', hrun, hl', ht'⟩ := frun_dead A hA' q₁ hl
    exact ⟨_, _, q', .cons q x A Act.skip x' q₁ out events q' hstep hrun, hl', ht'.trans ht⟩

/-- Inside the LIVE segment, before any TAKE, the flags of the non-forced marks are
skipped. -/
theorem frun_skip_flags : ∀ (ms : List Mark) (i : Nat), (∀ m ∈ ms, m ≠ Mark.f) →
    ∀ q : SState, q.live = true → q.taken = none → q.ord = i →
      ∃ out events q', FRun q (flagSyms true none none i ms) out events q' ∧
        q'.live = true ∧ q'.taken = none ∧ q'.ord = i + ms.length
  | [], i, _, q, hl, ht, ho => ⟨[], [], q, .nil q, hl, ht, by simpa using ho⟩
  | m :: ms, i, hms, q, hl, ht, ho => by
    have hm : m ≠ Mark.f := hms m List.mem_cons_self
    have hms' : ∀ m' ∈ ms, m' ≠ Mark.f := fun m' h => hms m' (List.mem_cons_of_mem m h)
    have hstep : selectStep (fun _ => Act.skip) q (Sym.flag m (true && decide (none = some i))
        (true && decide (none = some i))) =
        some (Sym.flag m q.first false, ⟨q.b0, q.live, false, q.ord + 1, none⟩) := by
      cases m with
      | y => simp [selectStep, hl, ht, selMark]
      | f => exact absurd rfl hm
      | n => simp [selectStep, hl, ht, selMark]
    obtain ⟨out, events, q', hrun, hl', ht', ho'⟩ := frun_skip_flags ms (i + 1) hms'
      ⟨q.b0, q.live, false, q.ord + 1, none⟩ hl rfl (by simp [ho])
    refine ⟨_, _, q', .cons q _ _ Act.skip _ _ out events q' hstep hrun, hl', ht', ?_⟩
    rw [ho']; simp only [List.length_cons]; omega

/-- A live untaken binder flag is taken. -/
theorem take_step (q : SState) (m : Mark) (hm : m = Mark.y ∨ m = Mark.f) (hl : q.live = true)
    (ht : q.taken = none) :
    selectStep (fun _ => Act.take) q (Sym.flag m false false) =
        some (Sym.flag m q.first true, ⟨q.b0, q.live, false, q.ord + 1, some q.ord⟩) ∧
      semanticTake (sig q) (Sym.flag m false false) Act.take = true := by
  rcases hm with rfl | rfl <;>
    simp [selectStep, hl, ht, selMark, semanticTake, sig, isTake]

theorem phRun_last : ∀ (p : Ph) (u : List Sym) (x : Sym), PhRun p (u ++ [x]) →
    phStep (u.foldl phStep p) x ≠ phBad
  | p, [], x, h => h.1
  | p, y :: u, x, h => phRun_last (phStep p y) u x h.2

/-- A list ending in a symbol other than `E`, inside a word followed by `E`, is a prefix of
the word itself. -/
theorem prefix_of_ne_E {l rowW rest : List Sym} {x : Sym} (hx : x ≠ Sym.E)
    (h : rowW ++ [Sym.E] = (l ++ [x]) ++ rest) : l ++ [x] <+: rowW := by
  rcases List.eq_nil_or_concat rest with hr | ⟨r₀, z, hr⟩
  · subst hr
    rw [List.append_nil] at h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact absurd this.symm hx
  · subst hr
    rw [List.concat_eq_append, ← List.append_assoc] at h
    have := (List.append_inj' h rfl).1
    exact ⟨r₀, this.symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem cbpFrame_sideIdx (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex (Tile.Construction.Seed.MacroSeedLane.sideIdx
        d) = d := by
  fin_cases d <;> rfl

/-- **The installed SELECT takes every binding candidate.** For a receiver context whose
input encodes the SELECT row with LIVE `(p, s)`, and every tile index `j` whose tile binds
the LIVE record across `segDir s`, the native SELECT of the context has an even semantic
TAKE station at the column of site `bindingSite n p s j`. -/
theorem takeRole_exists (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s)
    (j : Fin code.tiles.length)
    (hbind : tileAt code j ∈
        bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir s)) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) := by
  classical
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.selectWord.bits p s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨hp, dig, cb, probe, hfr, hw, hv⟩ := hEnc'
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set mk := Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s) with hmk
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hccn : cc.n = code.tiles.length := rfl
  obtain ⟨A, R, hAR, hA, -⟩ :=
    Tile.Construction.Select.Take.render_live_split cc hwf _ hfr.1 hw mk p (by rw [hccn]; exact hp)
        s rfl
  -- the marks of the LIVE segment
  set ms := cc.tab p s with hms
  have hmsEq : ms = List.ofFn (Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)) :=
    Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s
  have hmslen : ms.length = code.tiles.length := by rw [hmsEq, List.length_ofFn]
  have hjlt : j.val < ms.length := by rw [hmslen]; exact j.isLt
  have hbinds := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mp
      hbind).2
  have hget : ∀ (i : Nat) (hi : i < ms.length), ms[i] =
      Tile.Construction.Encoding.SideEncoder.markAt
      code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)
      ⟨i, by rw [← hmslen]; exact hi⟩ := by
    intro i hi
    simp only [hmsEq, List.getElem_ofFn]
  have hmj : ms[j.val] = Mark.y ∨ ms[j.val] = Mark.f := by
    rw [hget]
    have hne : Tile.Construction.Encoding.SideEncoder.markAt code hcode
        (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j ≠ Mark.n :=
      fun h => ((Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff code hcode _ _ j).mp h)
          hbinds
    revert hne
    cases Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j <;> simp
  have hnotf : ∀ m ∈ ms.take j.val, m ≠ Mark.f := by
    intro m hm hmf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.length_take] at hi
    have hi' : i < j.val := lt_of_lt_of_le hi (min_le_left _ _)
    rw [List.getElem_take, hget i (by omega)] at hmf
    have := Tile.Construction.Encoding.SideEncoder.f_is_last code hcode _ _ _ hmf j hbinds
    exact absurd (show j.val ≤ i from this) (by omega)
  have hsplit : ms = ms.take j.val ++ (ms[j.val] :: ms.drop (j.val + 1)) := by
    rw [← List.drop_eq_getElem_cons hjlt, List.take_append_drop]
  have hflags : Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 ms =
      Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 (ms.take j.val) ++
        (Sym.flag ms[j.val] false false ::
          Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
              (ms.drop (j.val + 1))) := by
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Take.Sites.flagSyms_append, List.length_take,
        Nat.min_eq_left (le_of_lt hjlt),
      zero_add]
    simp [Tile.Construction.Passes.Out.CarriedWord.flagSyms]
  set fj := Sym.flag ms[j.val] false false with hfj
  set pre := A ++ Sym.SEG true :: Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0
      (ms.take j.val)
    with hpre
  set rest' := Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
      (ms.drop (j.val + 1)) ++ R
    with hrest'
  have hrender : Tile.Construction.Passes.Out.CarriedWord.render cc mk = (pre ++ [fj]) ++
      rest' := by
    rw [hAR]
    have hem : mk.em = none := rfl
    have ht : mk.t = none := rfl
    rw [hem, ht, hflags]
    simp [hpre, hrest', List.append_assoc]
  -- phases and alphabet of the prefix through flag `j`
  obtain ⟨hph, -⟩ := render_phRun cc hfr mk rfl
  have hfjE : fj ≠ Sym.E := by simp [hfj]
  have hpfx : pre ++ [fj] <+: rowF cc mk :=
    prefix_of_ne_E hfjE (by rw [← render_eq_rowF]; exact hrender)
  obtain ⟨tl, htl⟩ := hpfx
  have hph' : PhRun ph0 (pre ++ [fj]) := phRun_prefix _ _ tl (by rw [htl]; exact hph)
  have hphPre : PhRun ph0 pre := phRun_prefix _ _ _ hph'
  have hphJ := phRun_last ph0 pre fj hph'
  have halpha : ∀ x ∈ pre ++ [fj], x ∈ selAlphabetF := fun x hx =>
    rowF_sel cc (p, s) x (by rw [← htl]; exact List.mem_append_left _ hx)
  -- the semantic run
  have hcount := Tile.Construction.Passes.Out.CarriedWord.render_count_live cc mk p s rfl hp.1 hp.2
  rw [hAR] at hcount
  simp only
      [List.count_append, List.count_cons,
      Tile.Construction.Passes.Out.CarriedWord.count_live_flagSyms,
    beq_self_eq_true, if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  obtain ⟨oA, eA, qA, runA, -, htA⟩ := frun_dead A hA0 Data.q0 rfl
  have htA' : qA.taken = none := htA
  have hseg : selectStep (fun _ => Act.skip) qA (Sym.SEG true) =
      some (Sym.SEG true, ⟨qA.b0, true, true, 0, qA.taken⟩) := rfl
  obtain ⟨oF, eF, qF, runF, hlF, htF, -⟩ := frun_skip_flags (ms.take j.val) 0 hnotf
    ⟨qA.b0, true, true, 0, qA.taken⟩ rfl htA' rfl
  have runPre := runA.append (.cons qA _ _ Act.skip _ _ oF eF qF hseg runF)
  obtain ⟨hstepT, hsem⟩ := take_step qF ms[j.val] hmj hlF htF
  -- the installed option path
  have hFact := Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
    (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
  obtain ⟨t0, hH, hc0⟩ := hFact.header_forward
  obtain ⟨t1, hP, hc1⟩ := effect_of_frun _ _ _ hFact runPre ph0 t0
    (fun x hx => halpha x (List.mem_append_left _ hx)) hphPre hc0
  obtain ⟨t2, hT⟩ := effect_of_cut _ _ _ hFact hstepT _ t1
    (halpha fj (List.mem_append_right _ (List.mem_singleton_self _))) hphJ
    (by simp [hfj, encF, enc]) hc1
  have hAll := hH.append (hP.append hT)
  set I₀ : List Bool := [true] ++ (pre.flatMap encF ++ (encF fj).take 4) with hI₀
  have hI : [true] ++ (pre.flatMap encF ++ (encF fj).take 5) = I₀ ++ [false] := by
    simp [hI₀, hfj, encF, enc]
  rw [hI] at hAll
  obtain ⟨u, o₁, o₂, e₁, e₂, -, he, P₁, P₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split I₀ [false] 3 t2 _ _ hAll
  cases P₂ with
  | cons _ _ _ out' ev' _ r hr hs hb hk hnil =>
  cases hnil
  have hev : namedTakeB u false r.bp r.t = true := by
    have hl := (Tile.Construction.Take.PrimeRecognition.expectedEvents_last_true (sig qF) fj
        Act.take 5).mpr
      ⟨rfl, hsem⟩
    have h2 : ([false] ++ (eA ++ (expectedEvents (sig qA) (Sym.SEG true) Act.skip
        (encF (Sym.SEG true)).length ++ eF) ++ expectedEvents (sig qF) fj Act.take 5)).getLast? =
        some true := by
      rw [List.getLast?_append, List.getLast?_append, hl]; rfl
    rw [he] at h2
    simpa using h2
  -- the word read by the receiver's SELECT
  have hword : context.selectWord.bits =
      I₀ ++ (false :: (false :: rest'.flatMap encF)) := by
    rw [hv]
    unfold Tile.Construction.Select.Payload.rowWord
    rw [hrender]
    simp [hI₀, hfj, encF, enc, Tile.Construction.Select.SiteIndex.bits, List.flatMap_append]
  have hcollt : I₀.length < context.selectWord.bits.length := by
    have hl := congrArg List.length hword
    simp only [List.length_append, List.length_cons] at hl
    omega
  have htake : context.selectWord.bits.take I₀.length = I₀ := by
    rw [hword, List.take_left' rfl]
  have hgetcol : context.selectWord.bits[I₀.length]'hcollt = false := by
    simp only [hword, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  let colF : Fin context.selectWord.bits.length := ⟨I₀.length, hcollt⟩
  have hpath : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false) 3
      (context.selectWord.bits.take colF.val) o₁ u := by
    change Tile.Construction.Select.PrefixEffect.OutputPath _ 3
        (context.selectWord.bits.take I₀.length) o₁ u
    rw [htake]; exact P₁.output
  have hread : r.b = context.selectWord.bits[colF.val]'colF.isLt := hb.trans hgetcol.symm
  let tr : SelectColumn (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false
      context.selectWord.bits colF := ⟨o₁, u, hpath, r, hr, hs, hread⟩
  have h8 := Tile.Construction.Select.PrefixStations.slot_eight_lt
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
    false r.b r.bp rfl hb
  let take : SelectStationRole :=
    ⟨context.selectWord, Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side), false,
        colF, tr, ⟨8, h8⟩,
      context.selectFrame hcode hseed, (cbpFrame_sideIdx (2 + context.side)).symm⟩
  refine ⟨take, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · have key : ∀ b : Bool, b = false →
        ∀ h8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).length,
        (((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).get ⟨8, h8⟩).2.2 = Tile.Construction.Select.Select.Mode.choice := by
      intro b hb' h8'
      subst hb'
      have hc := Tile.Construction.Native.SelectClassifier.even_commit_getElem
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) r.bp
      rw [List.get_eq_getElem, (List.getElem_eq_iff h8').mpr hc]
    exact key r.b hb h8
  · change namedTakeB r.s r.b r.bp r.t = true
    rw [hs, hb]; exact hev
  · change I₀.length = _
    have hlenF := Tile.Construction.Select.SiteIndex.len_flagSyms true none none 0 (ms.take j.val)
    rw [List.length_take, Nat.min_eq_left (le_of_lt hjlt)] at hlenF
    have hpreLen : (pre.flatMap encF).length = (Tile.Construction.Select.SiteIndex.bits A).length +
        6 + 6 * j.val := by
      rw [hpre, List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
      change (Tile.Construction.Select.SiteIndex.bits A).length + ((encF (Sym.SEG true)).length +
        (Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.flagSyms
            true none none 0 (ms.take j.val))).length) = _
      rw [hlenF]; simp [encF, enc]; ring
    have h4 : ((encF fj).take 4).length = 4 := by simp [hfj, encF, enc]
    rw [hI₀, List.length_append, List.length_append, hpreLen, h4, List.length_singleton]
    rw [hccn] at hA
    have hpos : 0 < code.tiles.length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjn := j.isLt
    have hs4 := s.isLt
    unfold Tile.Construction.Select.Sites.siteBit
        Tile.Construction.Select.PrefixStations.bindingSite
    have hk1 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        code.tiles.length = 4 * (p - 1) + s.val := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          j.val + code.tiles.length * (4 * (p - 1) + s.val) by ring,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hjn, zero_add]
    have hk2 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        (4 * code.tiles.length) = p - 1 := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          (code.tiles.length * s.val + j.val) + 4 * code.tiles.length * (p - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    rw [hk1, hk2]
    have hp1 : 1 ≤ p := hp.1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hA ⊢
    nlinarith

end

end Tile.Construction.Select.TakeRealized



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ Tile.Construction.Seed.MacroSeedWord.seedCB n, x.length =
        (Tile.Construction.Model.Scale.widths n).1 := by
  intro x hx
  simp only [Tile.Construction.Seed.MacroSeedWord.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  have h := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Spending keeps the counter widths. -/
theorem spend_widths {W : ℕ} (lo hi : ℕ) {cb : List (List (Bool × Bool))}
    (h : ∀ x ∈ cb, x.length = W) : ∀ x ∈ Tile.Construction.Chain.Word.spend lo hi cb, x.length =
        W := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi' : i < cb.length := by simpa [Tile.Construction.Chain.Word.spend] using hi
  have hlen : (cb[i]'hi').length = W := h _ (List.getElem_mem _)
  simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
  split
  · simp [Tile.Construction.Chain.Word.zeroW, hlen]
  · exact hlen

/-- The spent content of a pristine content is framed. -/
theorem framed_spent (k : ℕ) (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed (Tile.Construction.Chain.Word.spentContent k
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))) := by
  have h := framed_seed (code := code) (hcode := hcode) dig
  have hW := Tile.Construction.Model.PayloadScale.widths_pos code.tiles.length
  refine ⟨?_, ?_, h.2.2⟩
  · simp only [Tile.Construction.Chain.Word.spentContent,
      Tile.Construction.Select.CarriedWordSelection.codeContent,
      Tile.Construction.Chain.Word.length_spend]
    exact h.1
  · intro x hx
    have := spend_widths (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
      (seedCB_widths code.tiles.length) x hx
    exact List.ne_nil_of_length_pos (by omega)

/-- Spending a `codeContent` spends its counters. -/
theorem spentContent_codeContent (k : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    Tile.Construction.Chain.Word.spentContent k
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
            cb) probe := rfl

/-- The OUT marks of a `codeContent` are the SELECT input marks of `(a, outSide d (digVal dig))`. -/
theorem outMarks_codeContent (d : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (a : ℕ) :
    outMarks d (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        a =
      selInMarks (a, outSide d (digVal dig)) := rfl

/-- **The delivered word encodes its row.** The TDN.12 word `true :: bits (render (spentContent k c)
(outMarks d c a))` of the pristine content `c` with digits `dig` is a SELECT row `(a, outSide d
(digVal dig))` at the native counter width. -/
theorem encodes_delivered (dig : Bool × Bool) (k a : ℕ) (d : Fin 4)
    (ha : 1 ≤ a ∧ a ≤ code.tiles.length) {v : List Bool}
    (hv : v = true :: bits (render (Tile.Construction.Chain.Word.spentContent k
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)))
      (outMarks d (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        a))) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 v a
      (outSide d (digVal dig)) := by
  refine ⟨ha, dig, Tile.Construction.Chain.Word.spend (sTarget k)
      (Tile.Construction.Chain.Word.chainLast k)
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length),
        Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
    framed_spent k dig, spend_widths _ _ (seedCB_widths code.tiles.length), ?_⟩
  rw [hv, Tile.Construction.Select.Payload.rowWord, spentContent_codeContent, outMarks_codeContent]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Intake.DeliveredContext
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveredContext

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks outSide)

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.PayloadScale (r5C r5M R5Shape)

open Tile.Construction.Prefix.Source (ReceiverContext receiverC receiverM receiverProbe)

noncomputable section

section CastFields

variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)

end CastFields

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

variable (y : Position 2) (side : Fin 4) (gate head :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))

theorem deliveredContext_original_bits :
    (deliveredContext hcode y side gate head job version w dig u).original.bits =
      Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length w dig u :=
          rfl

/-- The original word of the delivered context, as the spent `outMarks` word of the pristine
content. -/
theorem deliveredContext_bits_render :
    (deliveredContext hcode y side gate head job version w dig u).original.bits =
      true :: bits (render (Tile.Construction.Chain.Word.spentContent (digVal dig)
        (codeContent code hcode dig (seedCB code.tiles.length) (seedProbe code.tiles.length)))
        (outMarks (-w) (codeContent code hcode dig (seedCB code.tiles.length)
          (seedProbe code.tiles.length)) (Tile.Construction.Model.WordCodec.tileIdx code u +
              1))) := by
  rw [deliveredContext_original_bits, Tile.Construction.Intake.DeliverySource.completedWord_eq]

/-- **The delivered input encodes its record.** For `u` in the inventory, the original word
encodes the record `tileIdx u + 1` on the OUT LIVE segment `outSide (-w) (digVal dig)`. -/
theorem deliveredContext_encodes (hu : u ∈ code.tileFinset) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (deliveredContext hcode y side gate head job version w dig u).original.bits
      (Tile.Construction.Model.WordCodec.tileIdx code u + 1) (outSide (-w) (digVal dig)) := by
  have hlt := (Tile.Construction.Model.WordCodec.tileOfId_tileIdx code hu).1
  exact Tile.Construction.Transport.SenderPrime.encodes_delivered (code := code) (hcode := hcode)
      dig (digVal dig)
    (Tile.Construction.Model.WordCodec.tileIdx code u + 1) (-w) ⟨by omega, by omega⟩
    (deliveredContext_bits_render hcode y side gate head job version w dig u)

end

end Tile.Construction.Intake.DeliveredContext



end

-- source: Tile.Construction.Intake.DeliveryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

/-- The side `e'` of `x = y + e.step` toward `y`: `sideStep e' = -e.step` iff
`y = destination (x, e')`. -/
theorem dest_iff (y : Position 2) (e : Direction 2) (e' : Fin 4) :
    destination (Position.translate e.step y, e') = y ↔ sideStep e' = -e.step := by
  show sideStep e' + (e.step + y) = y ↔ _
  constructor
  · intro h
    calc sideStep e' = (sideStep e' + (e.step + y)) - y - e.step := by abel
      _ = y - y - e.step := by rw [h]
      _ = -e.step := by abel
  · intro h
    rw [h]
    abel

/-- The segment direction of the side pointing back along `e` is `e`. -/
theorem segDir_of_sideStep (e : Direction 2) (e' : Fin 4) (h : sideStep e' = -e.step) :
    Tile.Construction.Select.CarriedWordSelection.segDir e' = e := by
  obtain ⟨ax, sg⟩ := e
  revert h
  fin_cases e' <;> fin_cases ax <;> cases sg <;> decide

/-- **BondSide.** A requested bond `0 < bondStrength t u e` toward `y` from `x = y + e.step` is
membership of `t` in the binding set of `u` across `segDir e'`, `e'` the side of `x` toward `y`. -/
theorem bondSide (hcode : code.Valid) (t u : TileType 2 (GluePort code.Label)) (e : Direction 2)
    (e' : Fin 4) (he : sideStep e' = -e.step) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode u
        (Tile.Construction.Select.CarriedWordSelection.segDir e') := by
  rw [segDir_of_sideStep e e' he]
  exact (Tile.Construction.Encoding.SideEncoder.mem_bindingSet_iff code hcode u e t).2 ⟨ht, hb⟩

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Intake.DeliveryGeometry



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem prefixColumn_bp (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    role.trace.writtenPrefix[j]? = some (prefixColumn role j hj).row.bp :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.1

/-- The complete output history is retained, so each column belongs to the same option path. -/
theorem prefixColumn_writtenPrefix (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    (prefixColumn role j hj).writtenPrefix = role.trace.writtenPrefix.take j :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).1

/-- An empty-input installed path emits nothing and keeps its control. -/
theorem outputPath_nil {D : Tile.Construction.Select.Select.Data} {s t : Nat} {out : List Bool}
    (h : Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t) : out = [] ∧ s = t := by
  cases h
  exact ⟨rfl,rfl⟩

/-- Two consecutive columns that retain the same complete output history have
matching control states. This uses option functionality, not output-only station aliases. -/
theorem column_state_join (side : Fin 4) (odd : Bool) (hW :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).WF) (word : List Bool) (j : Nat)
    (hj : j < word.length) (hnext : j + 1 < word.length)
    (a : SelectColumn side odd word ⟨j,hj⟩)
    (b : SelectColumn side odd word ⟨j+1,hnext⟩)
    (hout : b.writtenPrefix = a.writtenPrefix ++ [a.row.bp]) :
    b.row.s = a.row.t := by
  have hpath := b.path
  rw [List.take_succ_eq_append_getElem hj] at hpath
  obtain ⟨o₁,o₂,u,ho,P₁,P₂⟩ := Tile.Construction.Select.PrefixStations.outputPath_split _ _ hpath
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk hn =>
    obtain ⟨ho0,hend⟩ := outputPath_nil hn
    have hlen : a.writtenPrefix.length = o₁.length := by rw [a.path.length, P₁.length]
    have hp := List.append_inj (hout.symm.trans (by simpa only [ho0] using ho)) hlen
    have hstate := Tile.Construction.Return.Take.outputPath_unique hW a.path P₁ hp.1
    have hbp : r.bp = a.row.bp := by exact (List.cons.inj hp.2).1.symm
    have hrow : r = a.row := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop
      a.row r a.row_mem hr (hs.trans (hstate.symm.trans a.source_eq.symm))
      (hb.trans a.read_eq.symm) hbp
    exact b.source_eq.trans (hend.symm.trans (congrArg Tile.Construction.Select.Select.Row.t hrow))

theorem columnTrace_of_lt (take : SelectStationRole) (j : Nat) (hj : j < take.column.val) :
    columnTrace take j (Nat.le_of_lt hj) = prefixColumn take j hj := by
  simp only [columnTrace, dif_pos hj]

theorem columnTrace_last (take : SelectStationRole) :
    columnTrace take take.column.val le_rfl = take.trace := by
  simp only [columnTrace, dif_neg (Nat.lt_irrefl _)]

/-- Every selected column retains the complete emitted prefix of the final TAKE. -/
theorem columnTrace_writtenPrefix (take : SelectStationRole) (j : Nat)
    (hj : j ≤ take.column.val) :
    (columnTrace take j hj).writtenPrefix = take.trace.writtenPrefix.take j := by
  by_cases hlt : j < take.column.val
  · simpa only [columnTrace, dif_pos hlt] using prefixColumn_writtenPrefix take j hlt
  · have he : j = take.column.val := le_antisymm hj (Nat.le_of_not_gt hlt)
    subst j
    rw [columnTrace_last]
    have hlen : take.trace.writtenPrefix.length = take.column.val := by
      rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact (List.take_of_length_le (Nat.le_of_eq hlen)).symm

/-- Consecutive retained columns are consecutive states of the same installed path. -/
theorem columnTrace_join (take : SelectStationRole) (hodd : take.odd = false)
    (j : Nat) (hj : j < take.column.val) :
    (columnTrace take (j+1) (Nat.succ_le_iff.mpr hj)).row.s =
      (columnTrace take j (Nat.le_of_lt hj)).row.t := by
  apply column_state_join take.side take.odd
    (by rw [hodd]; exact Tile.Construction.Select.ExitTake.evenData_wf take.side)
    take.word.bits j (lt_trans hj take.column.isLt)
    (lt_of_le_of_lt (Nat.succ_le_iff.mpr hj) take.column.isLt)
  rw [columnTrace_writtenPrefix, columnTrace_writtenPrefix]
  have hjout : j < take.trace.writtenPrefix.length := by
    rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact hj
  rw [List.take_succ_eq_append_getElem hjout]
  have hb := prefixColumn_bp take j hj
  rw [List.getElem?_eq_getElem hjout] at hb
  rw [columnTrace_of_lt, Option.some.inj hb]

/-- Every retained column is nonempty, by the installed launch slot. -/
theorem columnMoves_pos (take : SelectStationRole) (j : Fin (take.column.val+1)) :
    0 < (columnMoves take j).length := by
  unfold columnMoves Tile.Construction.Passes.Cbp.StationLinks.stationMoves
  rw [List.length_map]
  obtain ⟨y,hy,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good take.side take.odd).head
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp
  by_contra hn
  have he : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp = [] :=
    List.length_eq_zero_iff.mp (by omega)
  simp only [he, List.head?_nil, reduceCtorEq] at hy

/-- All full columns through the final TAKE form one serial chain. -/
theorem fullColumns_serial (take : SelectStationRole) (hodd : take.odd = false) :
    Tile.Construction.Intake.DeliveryLinks.Serial ((List.finRange (take.column.val+1)).flatMap
        (columnMoves take)) := by
  refine (Tile.Construction.Passes.Fup.Links.serial_flatMap_succ take.column.val (columnMoves take)
    (fun j => Tile.Construction.Passes.Cbp.StationLinks.station_serial take.side take.odd take.frame
        take.frame_eq
      take.word.bits.length j.val _)
    (fun j => List.ne_nil_of_length_pos (columnMoves_pos take j)) ?_).1
  intro j a b ha hb
  have h₁ := columnMoves_pos take j.castSucc
  have h₂ := columnMoves_pos take j.succ
  have hg₁ : (columnMoves take j.castSucc)[(columnMoves take j.castSucc).length-1]'(by omega) =
      a := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact Option.some.inj ha
  have hg₂ : (columnMoves take j.succ)[0]'h₂ = b := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h₂] at hb
    exact Option.some.inj hb
  rw [← hg₁, ← hg₂]
  exact Tile.Construction.Passes.Cbp.StationLinks.column_seam take.side take.odd take.frame
      take.frame_eq
    take.word.bits.length j.val (lt_of_le_of_lt (Nat.succ_le_iff.mpr j.isLt) take.column.isLt)
    _ _ (columnTrace_join take hodd j.val j.isLt) h₁ h₂

/-- Enumerating a list by its finite indices preserves its mapped contents. -/
theorem map_finRange_get {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
    rfl

/-- Finite indices through a cut enumerate precisely the corresponding list prefix. -/
theorem map_finRange_take {α β : Type*} (l : List α) (f : α → β)
    (k : Nat) (hk : k ≤ l.length) :
    (List.finRange k).map (fun i : Fin k => f (l.get ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩)) =
      (l.map f).take k := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_take,
      Nat.min_eq_left hk]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_take, List.get_eq_getElem]
    rfl

/-- A completed earlier role column is exactly its positioned station list. -/
theorem entryScript_priorColumn (take : SelectStationRole) (j : Fin take.column.val) :
    entryScript (priorColumnRoles take j) = columnMoves take j.castSucc := by
  let tr := prefixColumn take j.val j.isLt
  let f := fun slot : Tile.Construction.Select.Select.Slot =>
    (take.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin take.side take.odd
            take.word.bits.length j.val)
        slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          take.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell take.side
            (take.odd,l))
          ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).tile slot.2.1
              tr.row)))
  have he := map_finRange_get
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots tr.row.b
        tr.row.bp) f
  calc
    entryScript (priorColumnRoles take j) =
        (List.finRange ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side
            take.odd).slots
          tr.row.b tr.row.bp).length).map (fun i => f
            (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
                tr.row.b tr.row.bp).get i)) := by
      unfold entryScript priorColumnRoles
      rw [List.map_map]
      rfl
    _ = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots tr.row.b
        tr.row.bp).map f := he
    _ = columnMoves take j.castSucc := by
      unfold columnMoves
      simp only [Fin.val_castSucc]
      rw [columnTrace_of_lt take j.val j.isLt]
      rfl

/-- The roles in the TAKE column enumerate its positioned station prefix. -/
theorem entryScript_currentColumn (take : SelectStationRole) :
    entryScript (currentColumnRoles take) =
      (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
  let f := fun slot : Tile.Construction.Select.Select.Slot =>
    (take.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin take.side take.odd
            take.word.bits.length
          take.column.val) slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          take.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell take.side
            (take.odd,l))
          ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).tile slot.2.1
              take.trace.row)))
  have he := map_finRange_take
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots take.trace.row.b
        take.trace.row.bp)
    f (take.slot.val+1) (Nat.succ_le_iff.mpr take.slot.isLt)
  calc
    entryScript (currentColumnRoles take) =
        (List.finRange (take.slot.val+1)).map (fun i => f
          (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
            take.trace.row.b take.trace.row.bp).get
              ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr take.slot.isLt)⟩)) := by
      unfold entryScript currentColumnRoles
      rw [List.map_map]
      rfl
    _ = (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      take.trace.row.b take.trace.row.bp).map f).take (take.slot.val+1) := he
    _ = (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
      congr 1
      unfold columnMoves
      simp only [Fin.val_last,columnTrace_last]
      rfl

/-- The prescribed physical list is a prefix of all full columns through the TAKE. -/
theorem entryScript_throughTake_prefix (take : SelectStationRole) :
    ∃ k, entryScript (rolesThroughTake take) =
      ((List.finRange (take.column.val+1)).flatMap (columnMoves take)).take k := by
  let prior := entryScript ((List.finRange take.column.val).flatMap (priorColumnRoles take))
  have hprior : prior = (List.finRange take.column.val).flatMap
      (fun j => columnMoves take j.castSucc) := by
    simp only [prior, entryScript, List.map_flatMap]
    congr 1
    funext j
    exact entryScript_priorColumn take j
  have hfull : (List.finRange (take.column.val+1)).flatMap (columnMoves take) =
      prior ++ columnMoves take (Fin.last take.column.val) := by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hprior]
  refine ⟨prior.length + (take.slot.val+1), ?_⟩
  rw [hfull, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← entryScript_currentColumn]
  simp only [rolesThroughTake, entryScript, List.map_append, prior]

/-- Every prescribed move links positively to its predecessor in the physical list. -/
theorem rolesThroughTake_serial (take : SelectStationRole) (hodd : take.odd = false) :
    Tile.Construction.Intake.DeliveryLinks.Serial (entryScript (rolesThroughTake take)) := by
  obtain ⟨k,hk⟩ := entryScript_throughTake_prefix take
  rw [hk]
  exact (fullColumns_serial take hodd).take k

end

end Tile.Construction.Progress.CaseEntrySf



end

-- source: Tile.Construction.Intake.ProspectiveReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.SourceSelection

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)

open Tile.Construction.Passes.Out.CarriedWord (outMarks)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)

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

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}

variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The actual selected root names the inventory index of its decoded source tile. -/
theorem selected_tile (sel : SourceSelection cert x u) :
    code.tileOfId sel.root.chosen.val = u := by
  obtain ⟨hp, hu⟩ := sel.value
  have ht : Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1)
      hp =
      code.tileOfId sel.root.chosen.val := by
    simp [Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.symm.trans hu.symm

theorem selected_index (sel : SourceSelection cert x u) :
    Tile.Construction.Model.WordCodec.tileIdx code u = sel.root.chosen.val := by
  calc
    _ = Tile.Construction.Model.WordCodec.tileIdx code (code.tileOfId sel.root.chosen.val) :=
      congrArg (Tile.Construction.Model.WordCodec.tileIdx code) (selected_tile sel).symm
    _ = _ := Tile.Construction.Model.WordCodec.tileIdx_tileOfId code hcode _ sel.chosen_lt

theorem context_encodes (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
          (chainId bay)) := by
  have hu : u ∈ code.tileFinset := by
    rw [← selected_tile sel]
    rw [Tile.Construction.Model.WordCodec.tileOfId_eq_getElem code _ sel.chosen_lt]
    simpa [Tile.Construction.Encoding.SideEncoder.tileAt, List.getElem_map] using
      Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset code
          ⟨sel.root.chosen.val, sel.chosen_lt⟩
  have h := Tile.Construction.Intake.DeliveredContext.deliveredContext_encodes hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay)) futureGate futureHead
    sel.root.word.job futureVersion (-sel.root.side) (chainDigits bay) u hu
  rw [selected_index sel, neg_neg, digVal_chainDigits] at h
  exact h

theorem bay_exit_segment (d : Fin 4) (bay : Fin 3) :
    Tile.Construction.Passes.Out.CarriedWord.outSide d (chainId bay) =
        exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d) bay := by
  have hi : (Tile.Construction.Chain.RetentionCommit.faceIdx
      (Tile.Construction.Model.ServiceInstallLayout.slotSite bay)).val = chainId bay := by
    fin_cases bay <;> rfl
  simpa only [hi, neg_neg, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex] using
    Tile.Construction.Model.WordCodec.outSide_neg_exit (-d) bay

theorem context_encodes_exit (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (context sel bay futureGate futureHead futureVersion).original.bits
      (sel.root.chosen.val + 1) (edge sel bay).2 := by
  rw [show (edge sel bay).2 = Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
      (chainId bay) from
    (bay_exit_segment sel.root.side bay).symm]
  exact context_encodes sel bay futureGate futureHead futureVersion

theorem selected_record (sel : SourceSelection cert x u)
    (hp : 1 ≤ sel.root.chosen.val + 1 ∧ sel.root.chosen.val + 1 ≤ code.tiles.length) :
    Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hp =
        u := by
  have ht : Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1)
      hp =
      code.tileOfId sel.root.chosen.val := by
    simp [Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt,
      CanonicalTargetCode.tileOfId, List.getD_eq_getElem?_getD, sel.chosen_lt]
  exact ht.trans (selected_tile sel)

/-- Membership uses the complete retained option path of this particular TAKE. -/
theorem take_mem (take : SelectStationRole) :
    take ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨⟨take.slot.val, Nat.lt_succ_self _⟩, List.mem_finRange _, ?_⟩
  cases take
  rfl

theorem prefix_mem (take : SelectStationRole) (column : Nat) (hlt : column < take.column.val)
    (slot : Fin ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      (Tile.Construction.Progress.CaseEntrySf.prefixColumn take column hlt).row.b
      (Tile.Construction.Progress.CaseEntrySf.prefixColumn take column hlt).row.bp).length) :
    Tile.Construction.Progress.CaseEntrySf.prefixStation take column hlt slot ∈
        Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨column, hlt⟩, List.mem_finRange _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨slot, List.mem_finRange _, rfl⟩

/-- Exact decoding is conditional on the future claim and the coherent SELECT list's cells.
No occurrence or current occupancy is asserted by this implication. -/
theorem decode_from_script (c : ReceiverContext code) {p : Nat} {side : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      c.original.bits p side)
    (take : SelectStationRole) (hrole : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take)
    (htake : take.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (c.centre hcode hseed) = some c.claimTile)
    (hall : ∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
        (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take),
      X a.1 = some a.2) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
        c.receiver = some t := by
  apply Tile.Construction.Progress.CaseEntrySf.take_decodes_exact c hEnc take hrole htake k hk hcol
      t hcand X hclaim
  · exact hall _ (List.mem_map.mpr ⟨take, take_mem take, rfl⟩)
  · intro j hj hlt h8
    exact hall _ (List.mem_map.mpr ⟨_, prefix_mem take _ hlt ⟨8, h8⟩, rfl⟩)

/-- A bay facing the requested target constructs a TAKE of that exact binding tile.
The seed-source branch is outside this nonseed SourceSelection factory. -/
theorem specified_take_exists_proof (y : Position 2) (e : Direction 2)
    (sel : SourceSelection cert (Position.translate e.step y) u) (bay : Fin 3)
    (hface : destination (edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (j : Fin code.tiles.length),
      let c := context sel bay futureGate futureHead futureVersion
      let k := Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length
        (sel.root.chosen.val + 1) (edge sel bay).2 j.val
      Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed c take ∧ take.IsTake ∧
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t ∧
      Tile.Construction.Intake.DeliveryLinks.Serial
          (Tile.Construction.Progress.CaseEntry.entryScript
          (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take)) ∧
      ∀ (X : RawAssembly 3 (GluePort String)),
        X (c.centre hcode hseed) = some c.claimTile →
        (∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
            (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take), X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t := by
  let c := context sel bay futureGate futureHead futureVersion
  have hEnc := context_encodes_exit sel bay futureGate futureHead futureVersion
  have hrec := selected_record sel hEnc.1
  have hback : Tile.Construction.Model.ServiceInstallLayout.sideStep (edge sel bay).2 =
      -e.step := by
    apply (Tile.Construction.Intake.DeliveryGeometry.dest_iff y e (edge sel bay).2).mp
    have he : edge sel bay = (Position.translate e.step y, (edge sel bay).2) := by
      apply Prod.ext
      · exact sel.root_sender
      · rfl
    rw [he] at hface
    exact hface
  have hbind : t ∈ Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hrec]
    exact Tile.Construction.Intake.DeliveryGeometry.bondSide hcode t u e (edge sel bay).2 hback ht
        hb
  obtain ⟨j, hjtile, hk, hcand⟩ :=
      Tile.Construction.Select.PrefixStations.exists_site_of_mem_bindingSet
    (hcode := hcode) hEnc.1 (edge sel bay).2 (2 + c.side) hbind
  have hbindj : Tile.Construction.Encoding.SideEncoder.tileAt code j ∈
      Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val + 1) hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir (edge sel bay).2) := by
    rw [hjtile]
    exact hbind
  obtain ⟨take, hrole, htake, hcol⟩ :=
    Tile.Construction.Select.TakeRealized.takeRole_exists (hcode := hcode) (hseed := hseed) c hEnc j
        hbindj
  refine ⟨take, j, hrole, htake, hk, hcol, hcand,
    Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_serial take hrole.2.2.1, ?_⟩
  intro X hclaim hall
  have hdec := decode_from_script c hEnc take hrole htake _ hk hcol t hcand X hclaim hall
  have hy : c.receiver = y := hface
  rw [hy] at hdec
  exact hdec

end

end Tile.Construction.Intake.ProspectiveReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.ProspectiveReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.ATAM.R5Service (Edge) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Intake.SourceSelection in
open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide) in
open Tile.Construction.Passes.Out.CarriedWord (outMarks) in
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha} {u : TileType 2 (GluePort code.Label)} (y : Position 2) (e : Direction 2)
    (sel : SourceSelection cert (Position.translate e.step y) u) (bay : Fin 3)
    (hface : destination (edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e),
    ∃ (take : SelectStationRole) (j : Fin code.tiles.length),
      let c := context sel bay futureGate futureHead futureVersion
      let k := Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length
        (sel.root.chosen.val + 1) (edge sel bay).2 j.val
      Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed c take ∧ take.IsTake ∧
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t ∧
      Tile.Construction.Intake.DeliveryLinks.Serial
          (Tile.Construction.Progress.CaseEntry.entryScript
          (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take)) ∧
      ∀ (X : RawAssembly 3 (GluePort String)),
        X (c.centre hcode hseed) = some c.claimTile →
        (∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
            (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take), X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t :=
  @Tile.Construction.Intake.ProspectiveReceiver.specified_take_exists_proof
end
