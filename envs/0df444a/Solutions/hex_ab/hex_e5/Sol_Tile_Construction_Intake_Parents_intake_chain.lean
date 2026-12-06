-- Prove2me | solution 1 for Tile.Construction.Intake.Parents.intake_chain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:50:11.314552+00:00
-- url     : https://prove2.me/submissions/ef979848-af33-4d54-bec1-79e0322eee4b

import Theorems.hex_65.hex_7c.Thm_Tile_Construction_Prefix_EvenSourceLabels_resetSpell_shaped
import Definitions.hex_36.hex_41.Def_Tile_Construction_Intake_Sites
import Definitions.hex_05.hex_e9.Def_Tile_Construction_Intake_TailRuns
import Theorems.hex_d9.hex_43.Thm_Tile_Construction_Intake_Chain_q6_chain
import Theorems.hex_ba.hex_86.Thm_Tile_Construction_Chain_Render_chain_parent_chain
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.Nat.Lemmas
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.GetElem
import Init.Util
import Mathlib.Data.List.Monad
import Init.Data.Array.Basic
import Init.Data.Sum.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Filter
import Lean
import Lean.Elab.Tactic
import Mathlib.Data.List.Infix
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
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Chain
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Data.Vector.Basic
import Init.Ext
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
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
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lex
import Mathlib.Order.RelClasses
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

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

-- source: Tile.Construction.Prefix.ReaderTriggerWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord

/-- State-only form of `qrun_append`, used to compose symbol and block facts
without imposing any claim about the driver's rewritten output. -/
theorem qrun_append_state (s : QState) (u v : List Bool) :
    (qrun s (u ++ v)).2 = (qrun (qrun s u).2 v).2 := by
  simp only [qrun_append]

/-- The header reaches MARK for either choice of each direction bit. -/
theorem header_state : ∀ d0 d1 : Bool, (qrun qInitial (header d0 d1)).2 = qMark := by
  decide +kernel

/-- Every allowed BODY symbol returns to BODY.  The cases are finite checks
against the emitted Q6SER transition table. -/
theorem bodySymbol_state (s : BodySymbol) :
    (qrun qBody (bodySymbolBits s)).2 = qBody := by
  cases s with
  | boundary mark dagger => cases mark <;> cases dagger <;> decide +kernel
  | segment bit => cases bit <;> decide +kernel
  | direction bit => cases bit <;> decide +kernel
  | flag a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Reading the tail-opening unmarked separator leaves BODY for the probe
digit state; its third input bit is the station used by the trigger theorem. -/
theorem body_separator_state :
    (qrun qBody (sepSym false)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- A single probe digit preserves the probe digit state, for either bit. -/
theorem probe_bit_state : ∀ b : Bool,
    (qrun QState.q_P_15_0_p (bitSym b)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- The separator closing the probe digits moves to the end-symbol state. -/
theorem probe_separator_state :
    (qrun QState.q_P_15_0_p (sepSym false)).2 = QState.q_E_15_0_p := by
  decide +kernel

/-- The end symbol reaches the emitted driver's DONE state. -/
theorem end_state :
    (qrun QState.q_E_15_0_p endSym).2 = QState.q_DONE_15_0_p := by
  decide +kernel

/-- Arbitrary finite BODY lists preserve BODY, by concatenating the
single-symbol state facts. -/
theorem bodyBits_state (body : List BodySymbol) :
    (qrun qBody (bodyBits body)).2 = qBody := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      change (qrun qBody (bodySymbolBits s ++ bodyBits body)).2 = qBody
      rw [qrun_append_state, bodySymbol_state, ih]

/-- The fifteen-counter block reaches BODY, inheriting arbitrary widths,
marks and digit values from the existing restoration theorem. -/
theorem counterBlock_state (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    (qrun qMark (counterBlock m c fs)).2 = qBody := by
  exact congrArg Prod.snd (counterBlock_restore m c fs hfs)

/-- Every delivered prefix reaches BODY immediately before its tail-opening
separator.  Exactly fifteen counters are required; their widths and contents,
the two direction bits and all BODY symbols are arbitrary. -/
theorem prefix_state (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) :
    (qrun qInitial (wordPrefix d0 d1 m c fs body)).2 = qBody := by
  unfold wordPrefix
  rw [qrun_append_state, qrun_append_state, header_state,
    counterBlock_state m c fs hfs, bodyBits_state]

/-- Arbitrary probe digit lists preserve the probe digit state. -/
theorem probeBits_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeBits ds)).2 = QState.q_P_15_0_p := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds)).2 = QState.q_P_15_0_p
      rw [qrun_append_state, probe_bit_state, ih]

/-- Probe digits followed by their separator and end symbol reach DONE. -/
theorem probeTail_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeTail ds)).2 = QState.q_DONE_15_0_p := by
  unfold probeTail
  rw [qrun_append_state, qrun_append_state, probeBits_state,
    probe_separator_state, end_state]

/-- Split the delivered input immediately before its tail-opening separator.
This associates the row producer's leading-bit format with the prefix theorem. -/
theorem deliveredWord_split (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) :
    deliveredWord d0 d1 m c fs body ds =
      wordPrefix d0 d1 m c fs body ++ sepSym false ++ probeTail ds := by
  simp [deliveredWord, deliveredTail, wordPrefix, header, List.append_assoc]

end Tile.Construction.Prefix.ReaderTriggerWord



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem prun_append (s : PState) (u v : List Bool) :
    prun s (u ++ v) = ((prun s u).1 ++ (prun (prun s u).2 v).1, (prun (prun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, prun, ih]

theorem digit_step : ∀ c seen v : Bool, (c = true ∨ seen = true) →
    prun (pP c seen) (bitSym v) = (bitSym (xor v c), pP (c && !v) true) := by
  decide +kernel

theorem head_step :
    prun pInitial ([true] ++ sepSym false) = ([true] ++ sepSym false, pP true false) := by
  decide +kernel

theorem close_step : ∀ c : Bool,
    prun (pP c true) (sepSym false ++ endSym) = (sepSym false ++ endSym, pDone c) := by
  decide +kernel

theorem digits_run : ∀ (ds : List Bool) (c seen : Bool), (c = true ∨ seen = true) →
    prun (pP c seen) (ds.flatMap bitSym) =
      ((decr c ds).1.flatMap bitSym, pP (decr c ds).2 (seen || !ds.isEmpty)) := by
  intro ds
  induction ds with
  | nil => intro c seen _; simp [prun, decr]
  | cons v ds ih =>
      intro c seen h
      rw [List.flatMap_cons, prun_append, digit_step c seen v h]
      simp only
      rw [ih (c && !v) true (Or.inr rfl)]
      simp [decr]

/-- **One PROBE6 pass on the word layer.**  On the probe word with a nonempty
value field `ds`, the driver writes the probe word of the decremented field and
ends in `pDone` of the final borrow. -/
theorem probe_pass_word (ds : List Bool) (hds : ds ≠ []) :
    prun pInitial (probeWord ds) = (probeWord (decr true ds).1, pDone (decr true ds).2) := by
  have hw : probeWord ds =
      ([true] ++ sepSym false) ++ (ds.flatMap bitSym ++ (sepSym false ++ endSym)) := by
    simp [probeWord]
  have hw' : probeWord (decr true ds).1 =
      ([true] ++ sepSym false) ++ ((decr true ds).1.flatMap bitSym ++
          (sepSym false ++ endSym)) := by
    simp [probeWord]
  rw [hw, hw', prun_append, head_step]
  simp only
  rw [prun_append, digits_run ds true false (Or.inl rfl)]
  simp only
  have hne : (false || !ds.isEmpty) = true := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons _ _ => rfl
  rw [hne, close_step]

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

/-- The decrement with borrow: `val` of the written field plus the borrow-out
times `2 ^ width` equals `val` of the read field minus the borrow-in, plus
`2 ^ width` when it wraps. -/
theorem decr_val : ∀ (c : Bool) (ds : List Bool),
    val (decr c ds).1 + (if c then 1 else 0) =
      val ds + (if (decr c ds).2 then 2 ^ ds.length else 0) := by
  intro c ds
  induction ds generalizing c with
  | nil => cases c <;> simp [decr, val]
  | cons v ds ih =>
      have h := ih (c && !v)
      simp only [decr, val, List.length_cons, pow_succ]
      cases hB : (decr (c && !v) ds).2 <;> simp only [hB] at h ⊢ <;>
        cases c <;> cases v <;> (try simp at h ⊢) <;> omega

/-- A nonzero field is decremented without wrap (key `continue`); the zero
field wraps (key `terminal`). -/
theorem decr_true (ds : List Bool) :
    val (decr true ds).1 + 1 = val ds + (if (decr true ds).2 then 2 ^ ds.length else 0) :=
  by simpa using decr_val true ds

theorem val_lt (ds : List Bool) : val ds < 2 ^ ds.length := by
  induction ds with
  | nil => simp [val]
  | cons v ds ih => cases v <;> simp [val, pow_succ] <;> omega

theorem borrow_iff_zero (ds : List Bool) : (decr true ds).2 = true ↔ val ds = 0 := by
  have h := decr_true ds
  have hl := val_lt (decr true ds).1
  rw [decr_length] at hl
  constructor
  · intro hb; rw [hb] at h; simp at h; omega
  · intro hz
    by_contra hb
    simp only [Bool.not_eq_true] at hb
    rw [hb] at h; simp at h; omega

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

theorem rowWord_val (ds : List Bool) : ∀ k, k ≤ val ds → val (rowWord ds k) = val ds - k := by
  intro k
  induction k with
  | zero => intro _; simp [rowWord]
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hne : val (rowWord ds k) ≠ 0 := by omega
      have hb : (decr true (rowWord ds k)).2 = false := by
        cases hbb : (decr true (rowWord ds k)).2
        · rfl
        · exact absurd ((borrow_iff_zero _).1 hbb) hne
      have h := decr_true (rowWord ds k)
      rw [hb] at h
      simp only [rowWord]
      simp at h
      omega

end Tile.Construction.Probe.Word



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

-- source: Tile.Construction.Prefix.ProbeStore
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem start_to_store (p : Parity) (s : State) (b : Bool) :
    startTile p s b xp = some (.north (.sa p s b)) := by
  cases p <;> simp [startTile, tile2, xp, xm, zp]

end Tile.Construction.Prefix.ProbeStore



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.ProbeGuide
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward)

theorem guide_port_match (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (.guide p next (outgoing i) : Label) =
      .guide p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

end Tile.Construction.Prefix.ProbeGuide



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The PROBE and Q6SER `toward` are the same function. -/
theorem probe_toward_eq (a b : Pt) :
    Tile.Construction.Prefix.ProbeNativeReturn.toward a b = toward a b := rfl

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

-- source: Tile.Construction.Prefix.ProbeStationShift
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStationShift

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

theorem store_bridge_bond (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).2 yp = some (.north (.bridge (transition p s b) 0 true)) := by
  simp [storeBridge, tile2, yp, ym]

end Tile.Construction.Prefix.ProbeStationShift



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

theorem fork_launch_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b zp = some (.north (.lo p (step s b).2 3)) := by
  simp [forkTile, xm, zp, yp]

end Tile.Construction.Prefix.ProbeStation



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

theorem head_receives : headTile ym = some resetEntry := by decide +kernel

/-- A completed semantic Q6SER station publishes precisely the reset
head's entry wire, matching the source `scan[-1].face('yp')` substitution. -/
theorem completed_fork_head_bond (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (h : (Tile.Construction.Prefix.Transition.step s b).2 = .done) :
    Tile.Construction.Prefix.Spelling.physicalSpell (Tile.Construction.Prefix.Station.forkTile true
        s b) yp =
      headTile ym := by
  rw [head_receives]
  have hport : Tile.Construction.Prefix.Station.forkTile true s b yp =
      some (.resetStart true .complete) := by
    simp [Tile.Construction.Prefix.Station.forkTile, Tile.Construction.Prefix.Station.resetKey, h,
      yp, Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.zp]
  change (Tile.Construction.Prefix.Station.forkTile true s b yp).map
    Tile.Construction.Prefix.Spelling.labelSpell = some resetEntry
  rw [hport]
  rfl

end Tile.Construction.Prefix.WorkingReset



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

/-- No serial tile has its input and output on one face (closed check per phase). -/
theorem in_ne_out (ph : Phase) : ∀ i, inFace ph i ≠ outFace ph i := by
  cases ph <;> decide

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

-- source: Tile.Construction.FrameZero.ProbeSemantics
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeSemantics

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

open Tile.Construction.FrameZero.Probe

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

theorem rlen_pos (p w : Bool) : 0 < rlen p w := by
  rw [rlen_val]; cases p <;> cases w <;> decide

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

theorem ret_adj_pt (p w : Bool) : ∀ i, i < rlen p w - 1 → i ≠ cDown p w →
    UnitStep (shPt (sourceStoreY w) (rpt p w i)) (shPt (sourceStoreY w) (rpt p w (i + 1))) ∧
    toward (shPt (sourceStoreY w) (rpt p w i)) (shPt (sourceStoreY w) (rpt p w (i + 1))) =
      rout p w i := by
  cases p <;> cases w <;> decide

/-- **Consecutive shifted return cells are neighbours through the output face** (off the
bridge). -/
theorem ret_adj (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) (hc : i ≠ cDown p w) :
    nbr (rcell p w i) (rout p w i) = rcell p w (i + 1) := by
  obtain ⟨hu, ht⟩ := ret_adj_pt p w i (by omega) hc
  unfold rcell
  rw [← ht, probe_toward_eq]
  exact toward_nbr _ _ hu

theorem ret_bridge_pt (p w : Bool) :
    shPt (sourceStoreY w) (rpt p w (cDown p w)) =
      ((if p then 5 else 3), sourceStoreY w + 1, 3) ∧
    shPt (sourceStoreY w) (rpt p w (cDown p w + 1)) =
      ((if p then 5 else 3), sourceStoreY w - 1, 3) := by
  cases p <;> cases w <;> decide

/-- The crossing tile's output face leads to the bridge cell. -/
theorem ret_bridge_in (p w : Bool) :
    nbr (rcell p w (cDown p w)) ym = bridgeCell p w := by
  unfold rcell bridgeCell
  rw [(ret_bridge_pt p w).1]
  simp only [cp]
  rw [nbr_ym]
  congr 1
  ring

/-- The bridge's output face leads to the next return cell. -/
theorem ret_bridge_out (p w : Bool) :
    nbr (bridgeCell p w) ym = rcell p w (cDown p w + 1) := by
  unfold rcell bridgeCell
  rw [(ret_bridge_pt p w).2]
  simp only [cp]
  rw [nbr_ym]

theorem guide_in_ne_out : ∀ i : Fin 63, gin i ≠ gout i := by decide

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem gin_zero : gin 0 = xm := by decide

theorem gout_last : gout 62 = xp := by decide

theorem guide_unit : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    UnitStep (thisPoint i) (thisPoint ⟨i.val + 1, h⟩) := by decide

theorem next_eq_this (i : Fin 63) (h : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, h⟩ := rfl

/-- **Consecutive guide cells are neighbours through the output face.** -/
theorem guide_adj (i : Fin 63) (h : i.val + 1 < 63) :
    nbr (cp (thisPoint i)) (gout i) = cp (thisPoint ⟨i.val + 1, h⟩) := by
  unfold gout
  rw [next_eq_this i h, probe_toward_eq]
  exact toward_nbr _ _ (guide_unit i h)

theorem guide_first : thisPoint 0 = (8, 1, 0) := by decide

theorem guide_last : thisPoint 62 = (30, 1, 0) := by decide

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom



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

theorem nt_north (n : NorthPort) : NonTerm (.north n) := fun _ h => by cases h

theorem nt_guide (p : Parity) (q : State) (g : GuidePort) : NonTerm (.guide p q g) :=
  fun _ h => by cases h

theorem fl {a c : TMove} (o : Direction 3) (l : Label) (h1 : nbr a.1 o = c.1)
    (h2 : a.2 o = some l) (h3 : c.2 o.opposite = some l) (h4 : NonTerm l) : FLink a c :=
  ⟨o, h1, l, h2, h3, h4⟩

theorem chain_join {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} (x y : α)
    (h₁ : List.IsChain R l₁) (h₂ : List.IsChain R l₂)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hxy : R x y) :
    List.IsChain R (l₁ ++ l₂) := by
  refine List.isChain_append.mpr ⟨h₁, h₂, fun a ha b hb => ?_⟩
  rw [hx, Option.mem_def, Option.some.injEq] at ha
  rw [hy, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  exact hxy

theorem range_chain {α : Type} {R : α → α → Prop} (n : ℕ) (f : ℕ → α)
    (h : ∀ i, i + 1 < n → R (f i) (f (i + 1))) : List.IsChain R ((List.range n).map f) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact h i hi

theorem last_range_map {α : Type} (n : ℕ) (hn : 0 < n) (f : ℕ → α) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  rw [List.getLast?_map, List.getLast?_range]
  simp [show n ≠ 0 by omega]

theorem head_range_map {α : Type} (n : ℕ) (hn : 0 < n) (f : ℕ → α) :
    ((List.range n).map f).head? = some (f 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map]
  rfl

theorem opp_ym : (ym : Direction 3).opposite = yp := rfl

theorem tile2_in (d₁ d₂ : Direction 3) (g₁ g₂ : Label) : tile2 d₁ g₁ d₂ g₂ d₁ = some g₁ := by
  simp [tile2]

theorem tile2_out' (d₁ d₂ : Direction 3) (g₁ g₂ : Label) (h : d₂ ≠ d₁) :
    tile2 d₁ g₁ d₂ g₂ d₂ = some g₂ := by
  simp [tile2, h]

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem reader_chain : List.IsChain FLink (readerPiece p s b) := by
  simp only [readerPiece, List.map_cons, List.map_nil]
  refine List.isChain_cons_cons.mpr ⟨fl xp (.north (.ln p s 0)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xp (.north (.ln p s 1)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl zm (.north (.bi p s)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xp (.north (.cp p s)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl (if b then yp else ym) (.north (.branch p s b)) ?_ ?_ ?_
      (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl xm (.north (.q p s b)) ?_ ?_ ?_ (nt_north _),
    List.isChain_cons_cons.mpr ⟨fl (if b then yp else ym) (.north (.d p s b)) ?_ ?_ ?_
      (nt_north _),
    List.isChain_singleton _⟩⟩⟩⟩⟩⟩⟩
  all_goals cases b
  all_goals first
    | (simp only [readerPos, Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY,
         Bool.false_eq_true, ↓reduceIte]
       first
        | (rw [nbr_xp]; norm_num) | (rw [nbr_xm]; norm_num) | (rw [nbr_yp]; norm_num)
        | (rw [nbr_ym]; norm_num) | (rw [nbr_zp]; norm_num) | (rw [nbr_zm]; norm_num))
    | (simp [rawTile, xp, xm, yp, ym, zp, zm, Direction.opposite, AxisSign.opposite])

end Station

end Tile.Construction.Probe.StationChain



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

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

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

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

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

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

end Tile.Construction.FrameZero.ProbeTailOwnFibre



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

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

theorem headE_P : headE .P = (-1, 2, 0, qHead) := by decide +kernel

theorem headE_X : headE .X = (-1, 18, -13, pLu .even pInitial) := by decide +kernel

end Tile.Construction.Chain.Chain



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

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- Consecutive template offsets differ by exactly one generation. -/
theorem rowOffset_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowOffset n m ds (k + 1) =
      Position.translate (rowOffset n m ds k) (pos 0 17 0) := by
  funext i
  fin_cases i <;>
    simp [rowOffset, probeTail_length_succ, Position.translate_apply, pos] <;> ring

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem cover_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : PortCover t) :
    PortCover (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨π a,π b,?_⟩
  intro d hd
  rcases h (π.symm d) ((map_ne_none f _).mp hd) with ha | hb
  · exact Or.inl (by simpa using congrArg π ha)
  · exact Or.inr (by simpa using congrArg π hb)

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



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

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Family.FamNativeCentre
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

noncomputable section

/-- Faces of a source-family generator (the general form of `Race55Source.claim_face`). -/
theorem stringFamily_face (i : Tile.Construction.Race.Race55Source.Index) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen i d =
      (Tile.Construction.Race.Race55Source.nativeTile i.2
          ((Tile.Construction.Race.Race55Source.rot i.1).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (i.1, g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode) (frame : Fin 4)

end Native

end

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Intake.TailConcrete
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Intake.TailConcrete

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell JobMode Tile3)

section Tail

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.RetResidue

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Return.Generated (cellPos)

open Tile.Construction.Race (Race55Source.ym)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem apexOff_last : apexOff (Fin.last 54) = Direction.step
    Tile.Construction.Race.Race55Source.ym := by
  funext i
  fin_cases i <;> simp [apexOff, Tile.Construction.Race.Race55Source.ym, Direction.step,
      AxisSign.coefficient]

end Tail

section Writes

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Probe.RowFrame (rowDriver rowParity rowOffset row_length_of_coupling)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.Probe (probeDriver)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Writes

end Tile.Construction.Intake.TailConcrete



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

theorem offN_eq (k : Fin 55) : offN k.val = apexOff k := by
  unfold offN apexOff
  by_cases h : k.val ≤ 18
  · simp [h]
  · simp [h, k.isLt]

theorem geo_out (k : Fin 55) : offN k.val + Direction.step (aOut k) = offN (k.val + 1) := by
  have hk := k.isLt
  unfold offN aOut
  rcases Nat.lt_or_ge k.val 18 with h | h
  · rw [if_pos h, if_pos (by omega : k.val ≤ 18), if_pos (by omega : k.val + 1 ≤ 18)]
    funext i
    fin_cases i <;> simp [Tile.Construction.Race.Race55Source.xp, Direction.step,
        AxisSign.coefficient]
    ring
  · rw [if_neg (by omega : ¬ k.val < 18), if_neg (by omega : ¬ k.val + 1 ≤ 18)]
    rcases Nat.lt_or_ge (k.val + 1) 55 with h2 | h2
    · rw [if_pos h2]
      by_cases h18 : k.val ≤ 18
      · rw [if_pos h18]
        have h18' : (k.val : ℤ) = 18 := by exact_mod_cast (by omega : k.val = 18)
        funext i
        fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
          AxisSign.coefficient] <;> omega
      · rw [if_neg h18, if_pos hk]
        funext i
        fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
          AxisSign.coefficient]
        ring
    · rw [if_neg (by omega : ¬ k.val + 1 < 55), if_neg (by omega : ¬ k.val ≤ 18), if_pos hk]
      have h54 : (k.val : ℤ) = 54 := by exact_mod_cast (by omega : k.val = 54)
      funext i
      fin_cases i <;> simp [Tile.Construction.Race.Race55Source.yp, Direction.step,
        AxisSign.coefficient] <;> omega

/-- **The faces of a framed bridge role**: the face `rotD 2 s e` of `apexTile s par k` is the
role's face `e`, spelled. -/
theorem apexTile_face (s : Fin 4) (par : Bool) (k : Fin 55) (e : Direction 3) :
    apexTile s par k (rotD 2 s e) =
      ((nativeTile (.apex par k) e).map (fun g => Tile.Construction.Race.Race55Source.spell
          (s, g))).map
        (Tile.Construction.Frames.Frozen.label 2) := by
  simp only [apexTile, Tile.Construction.Frames.Frozen.tile]
  rw [Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  change ((nativeTile (.apex par k) ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow (2 : Fin 4).val).inverse.rotateDirection (rotD 2 s e)))).map _).map _ = _
  simp only [rotD, QuarterTurn.rotateDirection_inverse]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.TailLaws
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Intake.TailLaws

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

section Corr

variable {L : Type} [DecidableEq L]

variable {S T V : System 3 L}

end Corr

section Census

open Tile.Construction.Race (Race55Source.ym)

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Intake.TailConcrete (apexTile)

open Tile.Construction.Intake.TailRuns (apexTile_face)

open Tile.Construction.Model.Witness (R5CodeData)

theorem aOut_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aOut k) = some (aOutLabel par k) :=
  (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexOut par k)

theorem aIn_spec (par : Bool) (k : Fin 55) :
    nativeTile (.apex par k) (aIn k) = some (aInLabel par k) :=
  (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr (.apexIn par k)

/-- The output port of `apex k` is opposite to the input port of `apex (k+1)`. -/
theorem aOut_opposite (k : ℕ) (hk : k + 1 < 55) :
    (aOut ⟨k, by omega⟩).opposite = aIn ⟨k + 1, hk⟩ := by
  unfold aOut aIn
  by_cases h : k < 18
  · rw [if_pos h, if_neg (by simp), if_pos (by simp; omega)]; rfl
  · rw [if_neg h, if_neg (by simp), if_neg (by simp; omega)]; rfl

theorem aInLabel_succ (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    aInLabel par ⟨k + 1, hk⟩ = aOutLabel par ⟨k, by omega⟩ := by
  unfold aInLabel aOutLabel
  rw [dif_neg (by simp), dif_neg (by simp; omega)]
  rfl

theorem rotD_opposite (s : Fin 4) (e : Direction 3) : rotD 2 s e.opposite =
    (rotD 2 s e).opposite := by
  simp only [rotD, QuarterTurn.rotateDirection_opposite]

end Census

end Tile.Construction.Intake.TailLaws



end

-- source: Tile.Construction.Probe.Lu
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Lu

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- The ordinary LU cannot trigger the source terminal-fork repair:
    its xm face is blank. -/
theorem sourceLu_terminal_false (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (sourceLu p s b) = false := by
  rfl

/-- The actual source repair fixes this constructor. -/
theorem sourceLu_repair (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.repair (sourceLu p s b) = sourceLu p s b := by
  simp only [Tile.Construction.FrameZero.Probe.repair, sourceLu_terminal_false,
    Bool.false_eq_true, ite_false]

/-- The physical lower port is retained exactly, including its source name. -/
theorem sourceLu_zm (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b zm = some
      (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3))) := by
  rfl

end

end Tile.Construction.Probe.Lu



end

-- source: Tile.Construction.Passes.Lift.SemanticWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock Tile.Gadgets.Competition

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Spelling

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

theorem station_last (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    (station T u s b).getLast? = some (last T u s b) := by
  simp only [station, stationPiece, List.map_append, List.map_cons, List.map_nil,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

end Tile.Construction.Passes.Lift.SemanticWord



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

/-- Splitting a retained word preserves the same source state and written prefix. -/
theorem q6Run_append (state : Tile.Construction.Prefix.State.State) (first rest : List Bool) :
    q6Run state (first ++ rest) =
      ((q6Run state first).1 ++ (q6Run (q6Run state first).2 rest).1,
        (q6Run (q6Run state first).2 rest).2) := by
  induction first generalizing state with
  | nil => rfl
  | cons bit first ih =>
    simp only [List.cons_append,q6Run,ih]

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

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at rotP_flat)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Gadgets.Competition (PositiveBond)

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

theorem colOrigin_succ (k : ℕ) :
    colOrigin (k+1) = Tile.Construction.Passes.Lift.SemanticWord.nextOrigin (colOrigin k) := by
  funext i
  fin_cases i <;>
    simp [colOrigin,Tile.Construction.Passes.Lift.SemanticWord.nextOrigin,Position.translate_apply,
      Tile.Checker.TreeStock.pos] <;> ring

/-- The flattened columns of the structural chronology are the chronology. -/
theorem flat_word (T : System 3 String) :
    ∀ (w : List Bool) (U : ℕ → Position 3) (s : Tile.Construction.Prefix.State.State),
      (∀ k, U (k+1) = Tile.Construction.Passes.Lift.SemanticWord.nextOrigin (U k)) →
      (List.finRange w.length).flatMap (fun col =>
          Tile.Construction.Passes.Lift.SemanticWord.station T (U col.val)
              (q6Run s (w.take col.val)).2 (w.get col)) =
        Tile.Construction.Passes.Lift.SemanticWord.word T (U 0) s w
  | [], U, s, _ => rfl
  | b :: w, U, s, hU => by
    show (List.finRange (w.length+1)).flatMap (fun col : Fin (w.length+1) =>
        Tile.Construction.Passes.Lift.SemanticWord.station T (U col.val)
            (q6Run s ((b :: w).take col.val)).2
          ((b :: w).get col)) = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have ih := flat_word T w (fun k => U (k+1)) (Tile.Construction.Prefix.Transition.step s b).2
      (fun k => hU (k+1))

    rw [Tile.Construction.Passes.Lift.SemanticWord.word,← hU 0,← ih]
    rfl

theorem stationOrigin_eq (L k : ℕ) (hk : k < L) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L k = colOrigin k := by
  funext i
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords L k hk 0
  fin_cases i
  · have := c0
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c1
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c2
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this

theorem q6Moves_eq (c : ReceiverContext code) (col : Fin c.original.bits.length) :
    c.q6Moves col = (Tile.Construction.Passes.Lift.SemanticWord.station (simulator code hcode hseed)
        (colOrigin col.val)
      (q6Run .head (c.original.bits.take col.val)).2 (c.original.bits.get col)).map (frame c) := by
  rw [← stationOrigin_eq _ _ col.isLt]
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece,if_true,Tile.Construction.Passes.Lift.SemanticWord.station,List.map_map]
  rfl

/-- The receiver Q6 columns, flattened, are the framed structural chronology. -/
theorem q6_flat (c : ReceiverContext code) :
    (List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col) =
      (Tile.Construction.Passes.Lift.SemanticWord.word (simulator code hcode hseed)
          (colOrigin 0) .head
        c.original.bits).map (frame c) := by
  rw [← flat_word _ c.original.bits colOrigin .head colOrigin_succ,List.map_flatMap]
  congr 1
  funext col
  exact q6Moves_eq c col

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Intake.ApexChain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ApexChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile)

open Tile.Construction.Return.RetNativeJ (rotD rotP)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Native.QT (rhoPow)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The faces of the framed claim: face `rotD 2 s e` is the RACE55 claim face `e`, spelled. -/
theorem claim_face (c : ReceiverContext code) (e : Direction 3) :
    c.claimTile (rotD 2 c.side e) =
      ((nativeTile .claim e).map (fun g => Tile.Construction.Race.Race55Source.spell
          (c.side, g))).map
        (Tile.Construction.Frames.Frozen.label 2) := by
  simp only [ReceiverContext.claimTile, Tile.Construction.Frames.Frozen.tile]
  rw [Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  change ((nativeTile .claim ((rhoPow c.side.val).inverse.rotateDirection
    ((rhoPow (2 : Fin 4).val).inverse.rotateDirection (rotD 2 c.side e)))).map _).map _ = _
  simp only [rotD, QuarterTurn.rotateDirection_inverse]

/-- **`apex k` is the positive parent of `apex (k+1)`.** -/
theorem apex_link (c : ReceiverContext code) (k : ℕ) (hk : k + 1 < 55) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k, by omega⟩))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex ⟨k+1, hk⟩)) := by
  have hgeo := Tile.Construction.Intake.TailRuns.geo_out ⟨k, by omega⟩
  rw [Tile.Construction.Intake.TailRuns.offN_eq ⟨k, by omega⟩] at hgeo
  have hoff : apexOff ⟨k+1, hk⟩ = apexOff ⟨k, by omega⟩ + (aOut ⟨k, by omega⟩).step := by
    rw [← Tile.Construction.Intake.TailRuns.offN_eq ⟨k+1, hk⟩]
    exact hgeo.symm
  refine ⟨(rotD 2 c.side (aOut ⟨k, by omega⟩)).opposite, ?_, ?_⟩
  · show Position.translate _ (Position.translate (c.centre hcode hseed)
        (rotP 2 c.side (apexOff ⟨k+1, hk⟩))) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff ⟨k, by omega⟩))
    rw [hoff, Tile.Construction.Return.RetNativeJ.rotP_add, Direction.step_opposite,
        Tile.Construction.Return.RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
        (c.side, aOutLabel (par c) ⟨k, by omega⟩)),
      ?_, ?_, strength_pos _⟩
    · show apexTile c.side (par c) ⟨k+1, hk⟩ _ = _
      rw [← Tile.Construction.Intake.TailLaws.rotD_opposite,
          Tile.Construction.Intake.TailLaws.aOut_opposite k hk,
        Tile.Construction.Intake.TailRuns.apexTile_face, Tile.Construction.Intake.TailLaws.aIn_spec,
        Tile.Construction.Intake.TailLaws.aInLabel_succ (par c) k hk]
      rfl
    · show apexTile c.side (par c) ⟨k, by omega⟩ _ = _
      rw [Direction.opposite_opposite, Tile.Construction.Intake.TailRuns.apexTile_face,
          Tile.Construction.Intake.TailLaws.aOut_spec]
      rfl

/-- **`apex 54` is the positive parent of the claim.** -/
theorem claim_link (c : ReceiverContext code) :
    Link hcode hseed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex (Fin.last 54)))
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) .claim) := by
  refine ⟨rotD 2 c.side Tile.Construction.Race.Race55Source.ym, ?_, ?_⟩
  · show Position.translate _ (c.centre hcode hseed) =
      Position.translate (c.centre hcode hseed) (rotP 2 c.side (apexOff (Fin.last 54)))
    rw [Tile.Construction.Intake.TailConcrete.apexOff_last,
        Tile.Construction.Return.RetNativeJ.rotD_step]
    simp only [Position.translate]
    abel
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
        (c.side, .centre)), ?_, ?_, strength_pos _⟩
    · show c.claimTile _ = _
      rw [claim_face, show nativeTile .claim Tile.Construction.Race.Race55Source.ym =
          some .centre from
        (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mpr .claimIn]
      rfl
    · show apexTile c.side (par c) (Fin.last 54) _ = _
      rw [← Tile.Construction.Intake.TailLaws.rotD_opposite,
        show Tile.Construction.Race.Race55Source.ym.opposite = aOut (Fin.last 54) from rfl,
        Tile.Construction.Intake.TailRuns.apexTile_face,
            Tile.Construction.Intake.TailLaws.aOut_spec]
      rfl

end

end Tile.Construction.Intake.ApexChain



end

-- source: Tile.Construction.Chain.Render
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Render

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Gadgets.Competition

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem pmS_eq (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) :
    Tile.Construction.Prefix.ProbeTailDrivers.pmS s x =
        (pmA x).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS pmA
  rw [List.map_zipWith]
  rfl

theorem routeS_eq (s : Fin 4) :
    ∀ xs, Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs =
      (routeA xs).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move)
  | [] => rfl
  | x :: xs => by
    rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, routeA, List.map_append, pmS_eq,
        routeS_eq s xs]

theorem walkMovesS_eq (s : Fin 4) (n m : ℕ) :
    Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s n m =
        (walkMovesT n m).map (Tile.Construction.Prefix.ProbeTailDrivers.renderMove s) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS walkMovesT walkA chainPieces
  rw [routeS_eq, List.map_map]
  rfl

theorem turnJ_zm (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zmD = zmD := by
  fin_cases j <;> rfl

theorem turnJ_zp (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zpD = zpD := by
  fin_cases j <;> rfl

theorem frame_zm (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zmD = (u zmD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zm j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zmD

theorem frame_zp (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zpD = (u zpD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zp j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zpD

theorem oldFork_zm (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zmD = none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zm]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zmD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem oldFork_zp (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zpD ≠ none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zp]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zpD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem fixed_of_zm (j : Fin 4) (u : PhysicalTile 3 String) (h : u zmD ≠ none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zmD
  rw [frame_zm, oldFork_zm] at hz
  exact h (Option.map_eq_none_iff.mp hz)

theorem fixed_of_zp (j : Fin 4) (u : PhysicalTile 3 String) (h : u zpD = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zpD
  rw [frame_zp, h] at hz
  exact oldFork_zp k p hz.symm

theorem frame_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Frames.Frozen.tile j u) :=
  Tile.Construction.Passes.Delay.DepositRepairStock.cover_image
      (Tile.Construction.Frames.Frozen.label j)
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)) u h

theorem fixed_of_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
      (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
    (he ▸ frame_cover j u h)

theorem cover_map {α β : Type} (f : α → β) (u : PhysicalTile 3 α)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (fun e => (u e).map f) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun e he => h e ((Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none f
      _).mp he)⟩

theorem cover_two {α : Type} (a b : Direction 3) (u : PhysicalTile 3 α)
    (h : ∀ e, e ≠ a → e ≠ b → u e = none) :
        Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u :=
  ⟨a, b, fun e he => by
    by_contra hc
    push Not at hc
    exact he (h e hc.1 hc.2)⟩

theorem tile2_cover (a b : Direction 3) (ga gb : Tile.Construction.Prefix.Return.Port) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.Return.tile2 a ga b gb) :=
  cover_two a b _ fun e h1 h2 => by simp [Tile.Construction.Prefix.Return.tile2, h1, h2]

theorem reset_cover (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.WorkingReset.resetTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.Stitch.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.Stitch.points
          p)[i.val]
        ((Tile.Construction.Prefix.Stitch.points p)[i.val + 1]'h)) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_pos h, if_neg h2]
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.WorkingReset.finalDirection p) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_neg h, if_neg h2]

theorem seal_serial_cover (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.SealLN.serialTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.SealLN.points p)[i.val]
        ((Tile.Construction.Prefix.SealLN.points p)[i.val + 1]'h))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_pos h, if_neg h1, if_neg h2]
  · refine cover_two Tile.Checker.TreeStock.zp
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_neg h, if_neg h1, if_neg h2]

/-- **The seam repair fixes every framed CHAIN role.** -/
theorem role_fixed (j : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
        r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
          r) := by
  rcases r with (⟨p, i⟩ | first) | (r | r)
  · exact fixed_of_cover j _ (reset_cover p i)
  · apply fixed_of_zm
    cases first <;> simp [Tile.Construction.Passes.Lift.ChainStock.faces,
        Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetFork, zmD, Tile.Construction.Prefix.Return.xp,
          Tile.Construction.Prefix.Return.zm]
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.Return.faces,
          Tile.Construction.Prefix.Return.facesWith,
        Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.forkTile, zmD,
            Tile.Construction.Prefix.Return.zm]
    | entrance i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.entranceTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.entranceTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | middle i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.middleTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.middleTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | terminal i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.terminalTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.terminalTile
      split_ifs <;> exact tile2_cover _ _ _ _
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.SealLN.faces,
          Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.forkTile, zmD, Tile.Checker.TreeStock.zm]
    | west i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | head i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | cap i =>
      by_cases h0 : i.val = 0
      · apply fixed_of_zp
        show (Tile.Construction.Prefix.SealLN.capTile i zpD).map
            Tile.Construction.Prefix.SealLN.spell = none
        simp [Tile.Construction.Prefix.SealLN.capTile, h0, zpD, Tile.Checker.TreeStock.zp]
      · apply fixed_of_cover
        show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
          (fun e => (Tile.Construction.Prefix.SealLN.capTile i e).map
              Tile.Construction.Prefix.SealLN.spell)
        apply cover_map
        have : Tile.Construction.Prefix.SealLN.capTile i =
            Tile.Construction.Prefix.SealLN.serialTile .cap
                (Tile.Construction.Prefix.SealLN.capIndex i) := by
          funext e
          simp [Tile.Construction.Prefix.SealLN.capTile, h0]
        rw [this]
        exact seal_serial_cover _ _

/-- **A frame-zero shared label of two repair-fixed tiles is a positive bond of
their lane images.** -/
theorem render_link (c : ReceiverContext code) {a b : PhysicalMove 3 String}
    (h : SParent a b)
    (ha : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile (c.side + 2) a.2) =
      Tile.Construction.Frames.Frozen.tile (c.side + 2) a.2)
    (hb : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) =
      Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) :
    Link hcode hseed (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)
      (c.place b.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side b.2) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
  rw [ha, hb]
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn e, ?_, ?_⟩
  · change Position.translate _ (c.place b.1) = c.place a.1
    rw [← place_step, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn l, ?_, ?_, strength_pos _⟩
    · change Tile.Construction.Frames.Frozen.tile c.turn b.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e) = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face, hl]
      rfl
    · change Tile.Construction.Frames.Frozen.tile c.turn a.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e).opposite = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, hr]
      rfl

theorem mem_zipWith_ex {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' → ∃ a b, x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, rfl⟩
    · exact mem_zipWith_ex f l l' x h

/-- The frame-zero CHAIN tiles are CHAIN role tiles. -/
theorem walkMovesT_role (n m : ℕ) :
    ∀ a ∈ walkMovesT n m, ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, a.2 =
        Tile.Construction.Passes.Lift.ChainStock.faces r := by
  intro a ha
  unfold walkMovesT at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  suffices h : ∀ xs, ∀ x ∈ routeA xs, ∃ r, x.node =
      Tile.Construction.Prefix.ProbeTailRouteChainReceiver.Node.role r by
    obtain ⟨r, hr⟩ := h _ x hx
    exact ⟨r, by simp [Ann.move, hr, Tile.Construction.Prefix.ProbeTailRouteChainReceiver.nodeTile]⟩
  intro xs
  induction xs with
  | nil => intro x hx; simp [routeA] at hx
  | cons y ys ih =>
    intro x hx
    rw [routeA, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold pmA at hx
      obtain ⟨_, r, rfl⟩ := mem_zipWith_ex _ _ _ _ hx
      exact ⟨r, rfl⟩
    · exact ih x hx

theorem isChain_mem {α : Type} {R : α → α → Prop} {P : α → Prop} :
    ∀ (l : List α), List.IsChain R l → (∀ a ∈ l, P a) →
      List.IsChain (fun a b => R a b ∧ P a ∧ P b) l
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, h, hP => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨⟨h.1, hP a (by simp), hP b (by simp)⟩,
      isChain_mem (b :: l) h.2 (fun x hx => hP x (List.mem_cons_of_mem _ hx))⟩

theorem chainMoves_eq (c : ReceiverContext code) :
    c.chainMoves = (walkMovesT c.C c.M).map
      (fun a => (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)) := by
  unfold ReceiverContext.chainMoves
  rw [walkMovesS_eq, List.map_map]
  rfl

/-- **The receiver CHAIN is a positive chain.** -/
theorem chain_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) c.chainMoves := by
  rw [chainMoves_eq]
  have h := (List.isChain_append.mp (chain_parent_chain c.C c.M)).1
  have h2 := isChain_mem (P := fun a => Fixed c.side a.2) _ h (fun a ha => by
    obtain ⟨r, hr⟩ := walkMovesT_role _ _ a ha
    show Fixed c.side a.2
    rw [hr]
    exact role_fixed _ r)
  exact (List.isChain_map _).mpr (h2.imp fun a b hab => render_link c hab.1 hab.2.1 hab.2.2)

end

end Tile.Construction.Chain.Render



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

theorem finRange_flatMap {α : Type} :
    ∀ (L : ℕ) (F : ℕ → List α),
      (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem intakeRoles_eq (c : ReceiverContext code) :
    intakeRoles hcode hseed c =
      q6Roles hcode hseed c ++ (p5Roles hcode hseed c ++
          (apexRoles hcode hseed c ++ [.claim])) := by
  unfold intakeRoles q6Roles p5Roles apexRoles
  simp only [List.append_assoc]

theorem row_move (c : ReceiverContext code) (row : Fin (c.height+1)) :
    ((List.finRange (c.probeMoves hcode hseed row).length).map
        (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
      resetRolesAt hcode hseed c row).map ReceiverRole.move =
      rowMoves hcode hseed c row.val := by
  rw [List.map_append, map_get_comp (c.probeMoves hcode hseed row)
    (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)]
  unfold resetRolesAt rowMoves
  by_cases h : row.val < c.height
  · rw [dif_pos h, if_pos h, map_get_comp (c.resetMoves hcode hseed ⟨row.val,h⟩)
      (fun i => (ReceiverRole.reset ⟨row.val,h⟩ i : ReceiverRole hcode hseed c))
      ReceiverRole.move (fun _ => rfl)]
    unfold ReceiverContext.probeMoves ReceiverContext.resetMoves
    rfl
  · rw [dif_neg h, if_neg h, List.map_nil]
    unfold ReceiverContext.probeMoves
    rfl

theorem rows_move (c : ReceiverContext code) :
    ((List.finRange (c.height+1)).flatMap fun row =>
        (List.finRange (c.probeMoves hcode hseed row).length).map
          (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
          resetRolesAt hcode hseed c row).map ReceiverRole.move =
      (List.range (c.height+1)).flatMap (rowMoves hcode hseed c) := by
  rw [List.map_flatMap, ← finRange_flatMap]
  congr 1
  funext row
  exact row_move c row

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

theorem q6Roles_move (c : ReceiverContext code) :
    (q6Roles hcode hseed c).map ReceiverRole.move =
      (List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col) := by
  unfold q6Roles
  rw [List.map_flatMap]
  congr 1
  funext col
  exact map_get_comp (c.q6Moves col)
    (fun i => (ReceiverRole.q6 col i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)

end

end Tile.Construction.Intake.Sites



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

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX start_to_store)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge store_bridge_bond)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints evenReturnPoints oddReturnPoints)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece thisPoint incoming outgoing guide_port_match)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece fork_guide_bond fork_launch_port)

theorem Span.one (a : TMove) : Span [a] a a :=
  ⟨List.isChain_singleton a, rfl, rfl⟩

theorem Span.join {xs ys : List TMove} {a z b w : TMove}
    (hx : Span xs a z) (hy : Span ys b w) (hzw : FLink z b) :
    Span (xs ++ ys) a w := by
  refine ⟨chain_join z b hx.chain hy.chain hx.last hy.head hzw, ?_, ?_⟩
  · simp [List.head?_append, hx.head]
  · simp [List.getLast?_append, hy.last]

theorem two_link {a c : Position 3} {di o co : Direction 3}
    {lin mid lout : Label}
    (hg : nbr a o = c) (hd : di ≠ o) (hn : NonTerm mid) :
    FLink (a, tile2 di lin o mid)
      (c, tile2 o.opposite mid co lout) :=
  fl o mid hg (tile2_out' di o lin mid hd.symm)
    (tile2_in o.opposite co mid lout) hn

theorem start_chain (p : Parity) (s : State) (b : Bool) :
    List.IsChain FLink (startL p s b) := by
  cases p <;> simp only [startL, Bool.false_eq_true, ↓reduceIte]
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
    all_goals
      simp only [startTile, startSecondTile, bridgeStartTile, northCornerTile,
        Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_zp, nbr_xm, nbr_xp, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩
    all_goals
      simp only [startTile, startSecondTile, bridgeStartTile, northCornerTile,
        Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_zp, nbr_xm, nbr_xp, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _

theorem start_span (p : Parity) (s : State) (b : Bool) :
    Span (startL p s b) (sa p s b) (sc p s b) := by
  refine ⟨start_chain p s b, ?_, ?_⟩
  · cases p <;> rfl
  · cases p <;> rfl

theorem reader_start (p : Parity) (s : State) (b : Bool) :
    FLink (readerPos b .branchLow, rawTile p s b .branchLow) (sa p s b) := by
  refine fl xm (.north (.sa p s b)) ?_ ?_ ?_ (nt_north _)
  · cases b <;>
      simp [sa, readerPos, Tile.Construction.Prefix.PrefixStructuralReader.readerPos, sourceStartY,
        nbr_xm, pos_eq_iff]
  · cases b <;> simp [rawTile, xm, yp, ym]
  · change startTile p s b xp = _
    exact start_to_store p s b

theorem count_pos (b w : Bool) : 0 < northRunCount b w := by
  cases b <;> cases w <;> norm_num [northRunCount]

theorem run_step (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i + 1 < kOf (transition p s b)) :
    FLink (runMove p s b i) (runMove p s b (i + 1)) := by
  have hn : i + 1 ≠ kOf (transition p s b) := by omega
  refine fl yp (.north (.northPath (transition p s b) (i + 1))) ?_ ?_ ?_
    (nt_north _)
  · simp [runMove, runP, nbr_yp, pos_eq_iff, Nat.cast_add, add_assoc]
  · simp [runMove, runNF, tile2, hn, yp, ym]
  · simp [runMove, runNF, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem run_span (p : Parity) (s : State) (b : Bool) :
    Span (runL p s b) (runMove p s b 0)
      (runMove p s b (kOf (transition p s b) - 1)) := by
  have hk : 0 < kOf (transition p s b) := count_pos b (step s b).1
  change Span ((List.range (kOf (transition p s b))).map (runMove p s b)) _ _
  exact ⟨range_chain _ _ (run_step p s b),
    head_range_map _ hk _, last_range_map _ hk _⟩

theorem corner_run (p : Parity) (s : State) (b : Bool) :
    FLink (sc p s b) (runMove p s b 0) := by
  refine fl yp (.north (.northPath (transition p s b) 0)) ?_ ?_ ?_ (nt_north _)
  · simp [sc, runMove, runP, nbr_yp, pos_eq_iff]
  · simp [sc, northCornerTile, tile2, yp, zm]
  · simp [runMove, runNF, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem run_store_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (runMove p s b (kOf (transition p s b) - 1)) (storeBridge p s b) := by
  have hk : 0 < kOf (transition p s b) := count_pos b (step s b).1
  have hl : kOf (transition p s b) - 1 + 1 = kOf (transition p s b) := by omega
  have hcast : ((kOf (transition p s b) - 1 : Nat) : Int) + 1 =
      (kOf (transition p s b) : Int) := by exact_mod_cast hl
  have hc : sourceStartY b + (kOf (transition p s b) : Int) =
      sourceStoreY (step s b).1 - 1 := run_count b (step s b).1
  change sourceStartY b + (kOf (transition p s b) : Int) = sourceStoreY (step s b).1 - 1 at hc
  refine fl yp (.north (.bridge (transition p s b) 0 false)) ?_ ?_ ?_ (nt_north _)
  · change nbr (runP p b (kOf (transition p s b) - 1)) yp =
      pos (storeX p) (sourceStoreY (step s b).1) 2
    have hcell : sourceStartY b + 1 + ((kOf (transition p s b) - 1 : Nat) : Int) + 1 =
        sourceStoreY (step s b).1 := by omega
    simpa only [runP, nbr_yp, hcell]
  · simp [runMove, runNF, tile2, hl, yp, ym]
  · simp [storeBridge, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem term_chain (p : Parity) (s : State) (b : Bool) :
    List.IsChain FLink (termL p s b) := by
  cases p <;> simp only [termL, Bool.false_eq_true, ↓reduceIte]
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩⟩
    all_goals
      simp only [termNF, transition, Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_xp, nbr_zm, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _
  · refine List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_,
      List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩⟩⟩⟩
    all_goals
      simp only [termNF, transition, Bool.false_eq_true, ↓reduceIte]
      apply two_link
      · simp [nbr_xp, nbr_zm, pos_eq_iff]
      · simp [xp, xm, yp, ym, zp, zm]
      · exact nt_north _

theorem term_span (p : Parity) (s : State) (b : Bool) :
    Span (termL p s b) (termFirst p s b) (termLast p s b) := by
  refine ⟨term_chain p s b, ?_, ?_⟩
  · cases p <;> rfl
  · cases p <;> rfl

theorem bridge_term (p : Parity) (s : State) (b : Bool) :
    FLink (storeBridge p s b) (termFirst p s b) := by
  refine fl yp (.north (.bridge (transition p s b) 0 true)) ?_
    (store_bridge_bond p s b) ?_ (nt_north _)
  · simp [storeBridge, termFirst, nbr_yp, pos_eq_iff]
  · cases p <;> simp [termFirst, termNF, transition, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem ret_input (p : Parity) (s : State) (b : Bool) (i : Nat) :
    (retMove p s b i).2 (rin p (step s b).1 i) =
      some (if i = cDown p (step s b).1 + 1 then
        .north (.bridge (transition p s b) 1 true)
      else .north (.returnPath (transition p s b) i)) := by
  change retNF (transition p s b) i (rin p (step s b).1 i) = _
  rw [retNF_tr]
  exact tile2_in _ _ _ _

theorem ret_output (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i < rlen p (step s b).1) :
    (retMove p s b i).2 (rout p (step s b).1 i) =
      some (if i = cDown p (step s b).1 then
        .north (.bridge (transition p s b) 1 false)
      else if i + 1 < rlen p (step s b).1 then
        .north (.returnPath (transition p s b) (i + 1))
      else .north (.lo p (step s b).2 0)) := by
  change retNF (transition p s b) i (rout p (step s b).1 i) = _
  rw [retNF_tr]
  exact tile2_out' _ _ _ _ (ret_in_ne_out p (step s b).1 i hi).symm

theorem ret_step (p : Parity) (s : State) (b : Bool) (i : Nat)
    (hi : i + 1 < rlen p (step s b).1) (hc : i ≠ cDown p (step s b).1) :
    FLink (retMove p s b i) (retMove p s b (i + 1)) := by
  have hc' : i + 1 ≠ cDown p (step s b).1 + 1 := by omega
  refine fl (rout p (step s b).1 i)
    (.north (.returnPath (transition p s b) (i + 1)))
    (ret_adj p (step s b).1 i hi hc) ?_ ?_ (nt_north _)
  · rw [ret_output p s b i (by omega)]
    simp [hc, hi]
  · rw [← ret_in_succ p (step s b).1 i hi, ret_input]
    simp [hc', hc]

theorem retA_span (p : Parity) (s : State) (b : Bool) :
    Span (retA p s b) (retMove p s b 0)
      (retMove p s b (cDown p (step s b).1)) := by
  have hc := cDown_lt p (step s b).1
  unfold retA
  refine ⟨range_chain _ _ ?_, head_range_map _ (by omega) _, ?_⟩
  · intro i hi
    exact ret_step p s b i (by omega) (by omega)
  · simpa using last_range_map (cDown p (step s b).1 + 1)
      (by omega) (retMove p s b)

theorem retB_span (p : Parity) (s : State) (b : Bool) :
    Span (retB p s b) (retMove p s b (cDown p (step s b).1 + 1))
      (retMove p s b (rlen p (step s b).1 - 1)) := by
  have hc := cDown_lt p (step s b).1
  let d := cDown p (step s b).1 + 1
  let n := rlen p (step s b).1 - d
  have hn : 0 < n := by dsimp [n, d]; omega
  change Span ((List.range n).map (fun j => retMove p s b (d + j))) _ _
  refine ⟨range_chain n _ ?_, ?_, ?_⟩
  · intro i hi
    have hi' : d + i + 1 < rlen p (step s b).1 := by
      dsimp [n, d] at hi ⊢
      omega
    have hd : d + i ≠ cDown p (step s b).1 := by dsimp [d]; omega
    simpa only [Nat.add_assoc] using ret_step p s b (d + i) hi' hd
  · simpa using head_range_map n hn (fun j => retMove p s b (d + j))
  · have he : d + (n - 1) = rlen p (step s b).1 - 1 := by
      dsimp [n, d]
      omega
    simpa only [he] using last_range_map n hn (fun j => retMove p s b (d + j))

theorem ret_into_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (retMove p s b (cDown p (step s b).1)) (returnBridge p s b) := by
  have hc := cDown_lt p (step s b).1
  refine fl ym (.north (.bridge (transition p s b) 1 false))
    (ret_bridge_in p (step s b).1) ?_ ?_ (nt_north _)
  · rw [← rout_cDown p (step s b).1, ret_output p s b _ (by omega)]
    simp
  · simp [returnBridge, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem ret_out_of_bridge (p : Parity) (s : State) (b : Bool) :
    FLink (returnBridge p s b) (retMove p s b (cDown p (step s b).1 + 1)) := by
  refine fl ym (.north (.bridge (transition p s b) 1 true))
    (ret_bridge_out p (step s b).1) ?_ ?_ (nt_north _)
  · simp [returnBridge, tile2, ym, yp]
  · rw [opp_ym, ← rin_cIn p (step s b).1, ret_input]
    simp

/-- Only endpoints of the existing four polylines are reduced here. -/
theorem ret_zero_cell (p w : Bool) :
    rcell p w 0 = pos 3 (sourceStoreY w + 1) 0 := by
  cases p <;> cases w <;> rfl

theorem ret_last_cell (p w : Bool) :
    rcell p w (rlen p w - 1) = pos (if p then 6 else 4) 1 0 := by
  cases p <;> cases w <;> rfl

theorem term_ret (p : Parity) (s : State) (b : Bool) :
    FLink (termLast p s b) (retMove p s b 0) := by
  refine fl xp (.north (.returnPath (transition p s b) 0)) ?_ ?_ ?_ (nt_north _)
  · change nbr (pos 2 (sourceStoreY (step s b).1 + 1) 0) xp =
      rcell p (step s b).1 0
    rw [ret_zero_cell, nbr_xp]
    rfl
  · change (tile2 zp
      (if p then .north (.oddRepair (transition p s b) 4)
        else .north (.evenDrop (transition p s b) 1))
      xp (.north (.returnPath (transition p s b) 0))) xp = _
    exact tile2_out' _ _ _ _ (by simp [xp, zp])
  · change (retMove p s b 0).2 xm = _
    rw [← rin_zero p (step s b).1, ret_input]
    simp

theorem lo_span (p : Parity) (s : State) (b : Bool) :
    Span (loL p s b) (loFirst p s b) (loLast p s b) := by
  refine ⟨?_, ?_, ?_⟩
  · cases p <;> simp only [loL, Bool.false_eq_true, ↓reduceIte]
    · refine List.isChain_cons_cons.mpr ⟨?_,
        List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
      all_goals
        simp only [loNF, Bool.false_eq_true, ↓reduceIte,
          Nat.reduceEqDiff, or_false, false_and]
        apply two_link
        · simp [nbr_xp, pos_eq_iff]
        · simp [xm, xp]
        · exact nt_north _
    · exact List.isChain_singleton _
  · cases p <;> rfl
  · cases p <;> rfl

theorem ret_lo (p : Parity) (s : State) (b : Bool) :
    FLink (retMove p s b (rlen p (step s b).1 - 1)) (loFirst p s b) := by
  have hp := rlen_pos p (step s b).1
  have hc := cDown_lt p (step s b).1
  have hd : rlen p (step s b).1 - 1 ≠ cDown p (step s b).1 := by omega
  have hn : ¬ (rlen p (step s b).1 - 1 + 1 < rlen p (step s b).1) := by omega
  refine fl xp (.north (.lo p (step s b).2 0)) ?_ ?_ ?_ (nt_north _)
  · change nbr (rcell p (step s b).1 (rlen p (step s b).1 - 1)) xp =
      pos (if p then 7 else 5) 1 0
    rw [ret_last_cell]
    cases p <;> simp [nbr_xp, pos_eq_iff]
  · rw [← rout_last p (step s b).1, ret_output p s b _ (by omega)]
    simp [hd, hn]
  · simp [loFirst, loNF, tile2] <;> first | rfl | (intro h; exact (h rfl).elim)

theorem guide_input (p : Parity) (q : State) (i : Fin 63) :
    guideTile p q i (gin i) = some (.guide p q (incoming i)) := by
  simp [guideTile, gin]

theorem guide_output (p : Parity) (q : State) (i : Fin 63) :
    guideTile p q i (gout i) = some (.guide p q (outgoing i)) := by
  change (if gout i = gin i then some (Label.guide p q (incoming i))
    else if gout i = gout i then some (Label.guide p q (outgoing i)) else none) = _
  simp [(guide_in_ne_out i).symm]

theorem guide_step (p : Parity) (q : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    FLink (gm p q i) (gm p q ⟨i.val + 1, hi⟩) := by
  refine fl (gout i) (.guide p q (outgoing i)) (guide_adj i hi)
    (guide_output p q i) ?_ (nt_guide _ _ _)
  change guideTile p q ⟨i.val + 1, hi⟩ (gout i).opposite = _
  rw [← guide_in_succ i hi, guide_input]
  exact congrArg some (guide_port_match p q i hi).symm

theorem guide_span (p : Parity) (q : State) :
    Span (guidePiece p q) (gm p q 0) (gm p q 62) := by
  change Span ((List.finRange 63).map (gm p q)) _ _
  refine ⟨?_, ?_, ?_⟩
  · refine List.isChain_iff_getElem.mpr fun i hi => ?_
    have hi' : i + 1 < 63 := by simpa using hi
    simpa using guide_step p q ⟨i, by omega⟩ hi'
  · rw [List.head?_map]
    rfl
  · rw [List.getLast?_map]
    rfl

theorem lo_guide (p : Parity) (s : State) (b : Bool) :
    FLink (loLast p s b) (gm p (step s b).2 0) := by
  refine fl xp (.guide p (step s b).2 .entrance) ?_ ?_ ?_ (nt_guide _ _ _)
  · change nbr (pos 7 1 0) xp = cp (thisPoint 0)
    rw [guide_first, nbr_xp]
    rfl
  · cases p <;> simp [loLast, loNF, tile2, xp, xm]
  · change guideTile p (step s b).2 0 xm = _
    rw [← gin_zero, guide_input]
    rfl

theorem guide_fork (p : Parity) (s : State) (b : Bool) :
    FLink (gm p (step s b).2 62) (pos 31 1 0, forkTile p s b) := by
  refine fl xp (.guide p (step s b).2 .fork) ?_ ?_ ?_ (nt_guide _ _ _)
  · change nbr (cp (thisPoint 62)) xp = pos 31 1 0
    rw [guide_last]
    change nbr (pos 30 1 0) xp = _
    rw [nbr_xp]
    rfl
  · change guideTile p (step s b).2 62 xp = _
    rw [← gout_last, guide_output]
    rfl
  · change forkTile p s b xm = _
    exact fork_guide_bond p s b

/-- The exact requested typed, nonterminal-labelled forward chain. -/
theorem station_chain (p : Tile.Construction.Prefix.ProbeReader.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    List.IsChain Tile.Construction.Probe.StationChain.FLink
      (Tile.Construction.Prefix.ProbeStation.stationPiece p s b) := by
  have hReader : Span (readerPiece p s b)
      (readerPos b .lu, rawTile p s b .lu)
      (readerPos b .branchLow, rawTile p s b .branchLow) :=
    ⟨reader_chain p s b, rfl, rfl⟩
  have h := hReader.join (start_span p s b) (reader_start p s b)
  have h := h.join (run_span p s b) (corner_run p s b)
  have h := h.join (Span.one (storeBridge p s b)) (run_store_bridge p s b)
  have h := h.join (term_span p s b) (bridge_term p s b)
  have h := h.join (retA_span p s b) (term_ret p s b)
  have h := h.join (Span.one (returnBridge p s b)) (ret_into_bridge p s b)
  have h := h.join (retB_span p s b) (ret_out_of_bridge p s b)
  have h := h.join (lo_span p s b) (ret_lo p s b)
  have h := h.join (guide_span p (step s b).2) (lo_guide p s b)
  have h := h.join (Span.one (pos 31 1 0, forkTile p s b)) (guide_fork p s b)
  rw [station_eq]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.chain

/-- A raw boundary lemma: the next station's translated LU, not another
LO-tail continuation. Source/installation transport is separate. -/
theorem station_next_reader (p : Parity) (s : State) (b b' : Bool) :
    FLink (pos 31 1 0, forkTile p s b)
      (pos 31 1 1, rawTile p (step s b).2 b' .lu) := by
  refine fl zp (.north (.lo p (step s b).2 3)) ?_
    (fork_launch_port p s b) ?_ (nt_north _)
  · rw [nbr_zp]
    rfl
  · change rawTile p (step s b).2 b' .lu zm = _
    simp [rawTile]

theorem station_last (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).getLast? = some (pos 31 1 0, forkTile p s b) := by
  have he : stationPiece p s b =
      (readerPiece p s b ++ startL p s b ++ runL p s b ++ [storeBridge p s b] ++
        termL p s b ++ retA p s b ++ [returnBridge p s b] ++ retB p s b ++
        loL p s b ++ guidePiece p (step s b).2) ++ [(pos 31 1 0, forkTile p s b)] := by
    rw [station_eq]
    simp only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]

/-- The final structural station follows the existing checked control translation. -/
theorem lastPair_result_numeric (q : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool)
    (w : List Bool) :
    (step (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).1
      (lastPair (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b w).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun q (b :: w)).2 := by
  induction w generalizing q b with
  | nil => exact (Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b).symm
  | cons b' w ih =>
    change (step (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b'
        w).1
      (lastPair (step (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 b' w).2).2 =
        Tile.Construction.Passes.Lift.ProbeState.sourceState
            (Tile.Construction.Probe.Word.prun (Tile.Construction.Prefix.Q6serGen.pdelta q b).2
            (b' :: w)).2
    rw [← Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b]
    exact ih (Tile.Construction.Prefix.Q6serGen.pdelta q b).2 b'

theorem lastPair_probeWord (ds : List Bool) (hds : ds ≠ []) :
    (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      .done (Tile.Construction.Probe.Word.decr true ds).2 := by
  have h := lastPair_result_numeric Tile.Construction.Prefix.Q6serGen.pInitial true
      (Tile.Construction.Probe.Word.probeWord ds).tail
  change (step (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).1
      (lastPair .head true (Tile.Construction.Probe.Word.probeWord ds).tail).2).2 =
      Tile.Construction.Passes.Lift.ProbeState.sourceState
          (Tile.Construction.Probe.Word.prun Tile.Construction.Prefix.Q6serGen.pInitial
          (Tile.Construction.Probe.Word.probeWord ds)).2 at h
  rw [Tile.Construction.Probe.Word.probe_pass_word ds hds] at h
  have hd (borrow : Bool) : Tile.Construction.Passes.Lift.ProbeState.sourceState
      (Tile.Construction.Prefix.Q6serGen.pDone borrow) = .done borrow := by
    cases borrow <;> rfl
  exact h.trans (hd _)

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

/-- Installed seam repair preserves the closed spelling of an internal typed face. -/
theorem stationTile_face (side : Fin 4) (t : PhysicalTile 3 Label) (e : Direction 3)
    (l : Label) (hl : t e = some l) (hnt : NonTerm l) :
    Tile.Construction.Prefix.ProbeTailDrivers.stationTileS side t
        (Tile.Construction.Family.OwnedFrame.turnJ (side + 2) e) =
      some (Tile.Construction.Frames.Frozen.label (side + 2) (labelSpell l)) := by
  exact Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face (side + 2)
    (Tile.Construction.FrameZero.Probe.repair (physicalSpell t)) e (labelSpell l)
    (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped l).2
        (repaired_nonterm_face t e l hl hnt)

/-- A typed forward station bond gives the actual positive bond after both repairs. -/
theorem installed_link (c : ReceiverContext code) (v : Position 3)
    {a b : PhysicalMove 3 Label} (h : FLink a b) :
    Link hcode hseed
      (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side a.2)
      (c.place (Position.translate v b.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side b.2) := by
  obtain ⟨out, hp, l, ha, hb, hnt⟩ := h
  have hback : Position.translate out.opposite.step b.1 = a.1 := by
    rw [← hp]
    exact nbr_nbr_opposite a.1 out
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn out.opposite, ?_, ?_⟩
  · rw [← place_step]
    have hv : Position.translate out.opposite.step (Position.translate v b.1) =
        Position.translate v a.1 := by
      rw [← hback]
      simp only [Position.translate]
      abel
    rw [hv]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn (labelSpell l), ?_, ?_, strength_pos _⟩
    · exact stationTile_face c.side b.2 out.opposite l hb hnt
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp, Direction.opposite_opposite]
      exact stationTile_face c.side a.2 out l ha hnt

/-- Whole typed chains transport without requiring terminal forks to be fixed tiles. -/
theorem installed_chain (c : ReceiverContext code) (v : Position 3)
    (route : List (PhysicalMove 3 Label)) (hc : List.IsChain FLink route) :
    List.IsChain (Link hcode hseed) (route.map fun a =>
      (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
          c.side a.2)) :=
  (List.isChain_map _).mpr (hc.imp fun _ _ h => installed_link c v h)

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

theorem probe_column_seam (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b b' : Bool) (k : Nat) :
    Link hcode hseed
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin (k + 1)))
        (pos 31 1 0, forkTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b))
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin k))
        (readerPos b' .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2
            b' .lu)) := by
  have h := installed_link (hcode := hcode) (hseed := hseed) c
    (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).origin
        (k + 1)))
    (station_next_reader (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b b')
  have he :
      placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
      c.side p).origin k))
      (readerPos b' .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2
          b' .lu) =
      (c.place (Position.translate
        (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
            p).origin (k + 1))) (pos 31 1 1)),
        Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side
          (rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) (step s b).2 b' .lu)) := by
    apply Prod.ext
    · change c.place (Position.translate (Position.translate v _) (pos (-1) 1 1)) =
        c.place (Position.translate (Position.translate v _) (pos 31 1 1))
      congr 1
      rw [Tile.Construction.Passes.Driver.Driver.origin_succ]
      change Position.translate (Position.translate v _) (pos (-1) 1 1) =
        Position.translate (Position.translate v (Position.translate (pos (-32) 0 0) _))
            (pos 31 1 1)
      funext a
      fin_cases a <;> dsimp [Position.translate, pos] <;> omega
    · rfl
  rw [he]
  exact h

theorem probe_pass_chain (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (w : List Bool) :
    List.IsChain (Link hcode hseed)
      (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
        (Tile.Construction.Tower.History.simulator code hcode hseed) s w).map
            (placedPlacement c v)) := by
  induction w generalizing s with
  | nil => exact List.isChain_nil
  | cons b w ih =>
    rw [probe_pass_cons, List.map_append, probe_station_eq]
    have hc := installed_chain (hcode := hcode) (hseed := hseed) c
      (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          p).origin w.length))
      _ (station_chain (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b)
    cases w with
    | nil =>
      rw [probe_pass_nil, List.map_nil, List.append_nil]
      exact hc
    | cons b' w =>
      exact chain_join _ _ hc (ih (step s b).2)
        (placed_station_last c _ _ s b) (probe_pass_head c v p (step s b).2 b' w)
        (probe_column_seam c v p s b b' w.length)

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

/-- The context PROBE list retains its installed row offset and current state transition. -/
theorem context_probe_chain (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List.IsChain (Link hcode hseed) (c.probeMoves hcode hseed row) := by
  unfold ReceiverContext.probeMoves Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
  rw [offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val))
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) .head
        (c.probeWord row.val), List.map_map]
  exact Tile.Construction.Probe.ForwardChain.probe_pass_chain c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (Tile.Construction.Probe.RowFrame.rowParity row.val) .head (c.probeWord row.val)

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

theorem reset_schedule_last (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side p
        n).map
      (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p (Fin.last 50))) := by
  simp only [Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS, List.map_append,
      List.getLast?_append]
  have hh : (((Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map
      (Move.toPlacement
      (simulator code hcode hseed))).map (lanePlacement c v)).getLast? =
      some (placedSourceMove c (Position.translate v
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col (-(n : Int)))))
          (Tile.Construction.Reset.TailHead.headSourceMove p (Fin.last 50))) := by
    change ((Tile.Construction.Prefix.ProbeTailDrivers.headMovesS c.side p n).map
        (laneMove c v)).getLast? = _
    rw [head_map_eq, finMap_last 51 (by omega)]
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

theorem tail_parent_step (v : Position 3) :
    Position.translate ym.step (v + pos 31 2 0) =
      v + pos 31 1 0 := by
  funext i
  fin_cases i
  · change (0 : Int) + (v 0 + 31) = v 0 + 31
    omega
  · change (-1 : Int) + (v 1 + 2) = v 1 + 1
    omega
  · change (0 : Int) + (v 2 + 0) = v 2 + 0
    omega

theorem continue_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn (bitOf p)) =
      Tile.Construction.Prefix.ProbeReader.labelSpell
        (.resetStart (bitOf p) .continueKey) := by
  cases p <;> rfl

theorem tail0_input (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.typedFaces
      (Tile.Construction.Reset.TailHead.tailRole p 0) ym =
        some (.continueIn (bitOf p)) := by
  rfl

theorem fork_continue_output (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done false) :
    Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b yp =
      some (.resetStart (bitOf p) .continueKey) := by
  simp [Tile.Construction.Prefix.ProbeStation.forkTile, hq,
    Tile.Construction.Prefix.ProbeStation.resetKey, xm, zp, yp]

theorem done_false_to_tail (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Tile.Construction.Prefix.ProbeState.State)
        (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done false) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        renderS c.side
          (Tile.Construction.Reset.TailHead.tailSourceMove p 0).2) := by
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn ym, ?_, ?_⟩
  · change Position.translate _ (c.place (v + pos 31 2 0)) = _
    rw [← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label (c.side + 2)
      (Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn (bitOf p))),
      ?_, ?_, strength_pos _⟩
    · change renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
          (Tile.Construction.Prefix.ProbeResetLN.typedFaces
            (Tile.Construction.Reset.TailHead.tailRole p 0)))
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym) = _
      exact Tile.Construction.Reset.ForwardChain.installed_face c.side _ ym
        (.continueIn (bitOf p)) (tail0_input p)
    · change stationTileS c.side
        (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym).opposite = _
      rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp]
      change stationTileS c.side
        (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) yp) = _
      rw [continue_spell]
      exact Tile.Construction.Probe.ForwardChain.stationTile_face c.side _ yp
        (.resetStart (bitOf p) .continueKey)
        (fork_continue_output p s b hq)
        (by intro q he; cases he)

theorem terminal_station_eq_seamFork
    (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done true) :
    stationTileS side
      (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b) =
        Tile.Construction.FrameZero.ApexSeamRepair.seamFork (side + 2) (bitOf p) := by
  have hd :=
    (Tile.Construction.FrameZero.ProbeSemantics.terminalFork_finalFork_iff
      (bitOf p) s b).mpr hq
  unfold stationTileS renderS
  rw [Tile.Construction.FrameZero.Probe.repair, if_pos hd,
    Tile.Construction.Probe.P5StructuralForkIdentity.terminal_fork_physical _ _ _ hq]
  exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork (side + 2) (bitOf p)

theorem done_true_to_apex (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Tile.Construction.Prefix.ProbeState.State)
        (b : Bool)
    (hq : (Tile.Construction.Prefix.ProbeState.step s b).2 = .done true) :
    Link hcode hseed
      (c.place (v + pos 31 1 0),
        stationTileS c.side
          (Tile.Construction.Prefix.ProbeStation.forkTile (bitOf p) s b))
      (c.place (v + pos 31 2 0),
        Tile.Construction.Intake.TailConcrete.apexTile c.side (bitOf p) 0) := by
  have he :
      (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite =
        Tile.Construction.Family.OwnedFrame.turnJ c.turn ym := by
    change (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) yp).opposite =
      Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) ym
    exact (Tile.Construction.Family.OwnedFrame.turnJ_opp (c.side + 2) yp).symm
  obtain ⟨hfork, hapex⟩ :=
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork_bonds_apexHead c.side (bitOf p)
  refine ⟨(Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite,
    ?_, ?_⟩
  · change Position.translate
      (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir (c.side + 2)).opposite.step
      (c.place (v + pos 31 2 0)) = c.place (v + pos 31 1 0)
    rw [he, ← place_step, tail_parent_step]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel c.side (bitOf p),
      ?_, ?_, strength_pos _⟩
    · exact hapex
    · rw [Direction.opposite_opposite,
        terminal_station_eq_seamFork c.side p s b hq]
      exact hfork

theorem head50_position (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1 =
      pos (-1) 18 0 := by
  funext i
  fin_cases i <;> rfl

theorem head50_launch (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.typedFaces
      (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51)) zp =
      some (.launch (Tile.Construction.Reset.TailHead.parityBit p)) := by
  have hlast :
      ¬ (Tile.Construction.Reset.TailHead.headIndex (50 : Fin 51)).val + 1 <
        (Tile.Construction.Prefix.ProbeResetLN.points .head).length := by
    change ¬ 50 + 1 < (Tile.Construction.Prefix.ProbeResetLN.points .head).length
    rw [Tile.Construction.Reset.TailHead.sourceHead_length]
    omega
  change Tile.Construction.Prefix.ProbeResetLN.serialTile
    (Tile.Construction.Reset.TailHead.parityBit p) .head
    (Tile.Construction.Reset.TailHead.headIndex (50 : Fin 51)) zp = _
  simp only [Tile.Construction.Prefix.ProbeResetLN.serialTile, dif_neg hlast,
    Tile.Construction.Prefix.ProbeResetLN.finalDirection,
    Tile.Construction.Prefix.ProbeResetLN.finalPort, if_pos]

theorem head_launch_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.ProbeResetLN.spell
      (.launch (Tile.Construction.Reset.TailHead.parityBit p)) =
    Tile.Construction.Prefix.ProbeReader.labelSpell
      (.north (.lo (bitOf p.flip) .head 3)) := by
  cases p <;> rfl

theorem head50_to_flipped_lu (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Link hcode hseed
      (c.place
        (v + (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).1),
        renderS c.side
          (Tile.Construction.Reset.TailHead.headSourceMove p (50 : Fin 51)).2)
      (c.place (v + pos (-1) 18 1), luS c.side p.flip .head) := by
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn zm, ?_, ?_⟩
  · change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn zm).step
      (c.place (v + pos (-1) 18 1)) = _
    rw [← place_step, head50_position]
    apply congrArg c.place
    funext i
    fin_cases i
    · change (0 : Int) + (v 0 + (-1)) = v 0 + (-1)
      omega
    · change (0 : Int) + (v 1 + 18) = v 1 + 18
      omega
    · change (-1 : Int) + (v 2 + 1) = v 2 + 0
      omega
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn
      (Tile.Construction.Prefix.ProbeReader.labelSpell
        (.north (.lo (bitOf p.flip) .head 3))),
      ?_, ?_, strength_pos _⟩
    · change stationTileS c.side
        (Tile.Construction.Prefix.ProbeReader.rawTile
          (bitOf p.flip) .head false .lu)
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) zm) = _
      exact Tile.Construction.Probe.ForwardChain.stationTile_face c.side _ zm
        (.north (.lo (bitOf p.flip) .head 3))
        (by rfl) (by intro q h; cases h)
    · rw [← Tile.Construction.Family.OwnedFrame.turnJ_opp]
      change renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell
          (Tile.Construction.Prefix.ProbeResetLN.typedFaces
            (Tile.Construction.Reset.TailHead.headRole p (50 : Fin 51))))
        (Tile.Construction.Family.OwnedFrame.turnJ (c.side + 2) zp) = _
      rw [← head_launch_spell]
      exact Tile.Construction.Reset.ForwardChain.installed_face c.side _ zp
        (.launch (Tile.Construction.Reset.TailHead.parityBit p)) (head50_launch p)

end

end Tile.Construction.Reset.ProbeResetSeams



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

theorem snoc_exists {A : Type} :
    ∀ xs : List A, xs ≠ [] → ∃ ys a, xs = ys ++ [a]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: xs, _ => by
      obtain ⟨ys, z, hz⟩ := snoc_exists (b :: xs) (by simp)
      refine ⟨a :: ys, z, ?_⟩
      simpa only [List.cons_append] using congrArg (List.cons a) hz

theorem mem_of_head {A : Type} {xs : List A} {a : A}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons b bs =>
      have he : b = a := Option.some.inj h
      subst b
      exact List.mem_cons_self

/-- Extract the actual last member and the bond to an appended exit.
The exit is not claimed to be a member of the original list. -/
theorem last_pair {A : Type} {R : A → A → Prop} (exit : A) :
    ∀ xs : List A, xs ≠ [] → List.IsChain R (xs ++ [exit]) →
      ∃ a, xs.getLast? = some a ∧ a ∈ xs ∧ R a exit
  | [], h, _ => (h rfl).elim
  | [a], _, h => by
      refine ⟨a, rfl, List.mem_cons_self, ?_⟩
      exact (List.isChain_cons_cons.mp h).1
  | a :: b :: xs, _, h => by
      have ht : List.IsChain R ((b :: xs) ++ [exit]) :=
        (List.isChain_cons_cons.mp h).2
      obtain ⟨z, hz, hmem, hstep⟩ :=
        last_pair exit (b :: xs) (by simp) ht
      refine ⟨z, ?_, List.mem_cons_of_mem a hmem, hstep⟩
      change ([a] ++ (b :: xs)).getLast? = some z
      rw [List.getLast?_append, hz] <;> rfl

/-- Only common source labels and rigid geometry are transported. -/
theorem plain_link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) {a b : BMove} (h : SParent a b) :
    Link hcode hseed (plainImage c a) (plainImage c b) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn e, ?_, ?_⟩
  · change Position.translate _ (c.place b.1) = c.place a.1
    rw [← place_step, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn l, ?_, ?_,
      strength_pos (hcode := hcode) (hseed := hseed) (Tile.Construction.Frames.Frozen.label c.turn
          l)⟩
    · change Tile.Construction.Frames.Frozen.tile c.turn b.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e) = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face, hl] <;> rfl
    · change Tile.Construction.Frames.Frozen.tile c.turn a.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e).opposite = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, hr] <;> rfl

/-- Asymmetric transport: the Q6 parent is NOT passed through renderS. -/
theorem mixed_link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) {a b : BMove}
    (h : SParent a b) (hb : Fixed c.side b.2) :
    Link hcode hseed (plainImage c a) (p5Image c b) := by
  change Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) =
    Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2 at hb
  change Link hcode hseed (plainImage c a)
    (c.place b.1, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2))
  rw [hb]
  exact plain_link hcode hseed c h

theorem walk_head (n m : ℕ) :
    (walkMovesT n m).head? = some (chainStart n) := by
  rfl

theorem walk_nonempty (n m : ℕ) : walkMovesT n m ≠ [] := by
  intro h
  have hh := walk_head n m
  rw [h] at hh
  cases hh

theorem chainStart_mem (n m : ℕ) : chainStart n ∈ walkMovesT n m :=
  mem_of_head (walk_head n m)

theorem chainStart_tile (n : ℕ) :
    (chainStart n).2 = Tile.Construction.Prefix.WorkingReset.headTile := rfl

theorem chainStart_pos (n : ℕ) :
    (chainStart n).1 = pos (32 * ((n : ℤ) + 2) - 1) 2 0 := by
  change Tile.Construction.Chain.Chain.cellPos
    (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((n : ℤ) + 2))
      (Tile.Construction.Chain.Chain.headE .P).cell) = _
  rw [Tile.Construction.Chain.Chain.headE_P]
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, Tile.Construction.Chain.Chain.Entry.cell, pos] <;> ring

theorem chain_head (c : ReceiverContext code) :
    c.chainMoves.head? = some (p5Image c (chainStart c.C)) := by
  rw [chainMoves_eq, List.head?_map, walk_head] <;> rfl

theorem walk_fixed (s : Fin 4) (n m : ℕ) (a : BMove)
    (ha : a ∈ walkMovesT n m) : Fixed s a.2 := by
  obtain ⟨r, hr⟩ := walkMovesT_role n m a ha
  unfold Fixed
  rw [hr]
  exact role_fixed (s + 2) r

theorem exit_tile (n m : ℕ) :
    (exitT n m).2 = Tile.Construction.Probe.Lu.sourceLu false .head false := rfl

theorem exit_pos (n m : ℕ) :
    (exitT n m).1 = pos (32 * ((n : ℤ) - m) - 1) 18 (-13) := by
  change Tile.Construction.Chain.Chain.cellPos
    (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((n : ℤ) - m))
      (Tile.Construction.Chain.Chain.headE .X).cell) = _
  rw [Tile.Construction.Chain.Chain.headE_X]
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, Tile.Construction.Chain.Chain.Entry.cell, pos] <;> ring

theorem exit_fixed (s : Fin 4) (n m : ℕ) : Fixed s (exitT n m).2 := by
  unfold Fixed
  rw [exit_tile]
  apply fixed_of_zm
  change Tile.Construction.Probe.Lu.sourceLu false .head false zm ≠ none
  rw [Tile.Construction.Probe.Lu.sourceLu_zm] <;> simp

theorem walk_last_to_exit (n m : ℕ) :
    ∃ a, (walkMovesT n m).getLast? = some a ∧
      a ∈ walkMovesT n m ∧ SParent a (exitT n m) :=
  last_pair (exitT n m) (walkMovesT n m) (walk_nonempty n m)
    (chain_parent_chain n m)

theorem original_length (c : ReceiverContext code) :
    c.original.bits.length = c.C + 2 := by
  rw [c.word_eq]
  exact c.fields.full_length

/-- Exact final source state, not only qdone = true. -/
theorem original_done (c : ReceiverContext code) :
    (q6Run .head c.original.bits).2 = .done := by
  have hn : (Tile.Construction.Prefix.ReaderWord.qrun Tile.Construction.Prefix.Q6serGen.qInitial
      c.original.bits).2 =
      Tile.Construction.Prefix.Q6serGen.QState.q_DONE_15_0_p := by
    rw [c.word_eq]
    unfold Tile.Construction.Prefix.ReaderChainJoin.DeliveredInput.word
    rw [Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord_split,
      Tile.Construction.Prefix.ReaderTriggerWord.qrun_append_state,
      Tile.Construction.Prefix.ReaderTriggerWord.qrun_append_state,
      Tile.Construction.Prefix.ReaderTriggerWord.prefix_state _ _ _ _ _ c.fields.fields_length _,
      Tile.Construction.Prefix.ReaderTriggerWord.body_separator_state,
      Tile.Construction.Prefix.ReaderTriggerWord.probeTail_state]
  have h := congrArg Prod.snd
    (q6Run_sourceState Tile.Construction.Prefix.Q6serGen.qInitial c.original.bits)
  change (q6Run .head c.original.bits).2 =
    Tile.Construction.Prefix.Q6serGen.sourceState
      (Tile.Construction.Prefix.ReaderWord.qrun Tile.Construction.Prefix.Q6serGen.qInitial
          c.original.bits).2 at h
  rw [hn] at h
  exact h

/-- Last station of an arbitrary nonempty word; no controller enumeration. -/
theorem word_snoc_last (S : System 3 String) :
    ∀ (pre : List Bool) (k : ℕ) (s : Tile.Construction.Prefix.State.State) (bit : Bool),
      (Tile.Construction.Passes.Lift.SemanticWord.word S (colOrigin k) s (pre ++ [bit])).getLast? =
        some (Tile.Construction.Passes.Lift.SemanticWord.last S (colOrigin (k + pre.length))
          (q6Run s pre).2 bit)
  | [], k, s, bit => by
      simpa only [List.nil_append, Tile.Construction.Passes.Lift.SemanticWord.word,
        List.append_nil, List.length_nil, Nat.add_zero, q6Run] using
        Tile.Construction.Passes.Lift.SemanticWord.station_last S (colOrigin k) s bit
  | b :: pre, k, s, bit => by
      rw [List.cons_append, Tile.Construction.Passes.Lift.SemanticWord.word,
        ← colOrigin_succ, List.getLast?_append,
        word_snoc_last S pre (k + 1) (Tile.Construction.Prefix.Transition.step s b).2 bit]
      <;> simp only [Option.some_or, List.length_cons, q6Run,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem q6_last_of_snoc (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) (pre : List Bool) (bit : Bool)
    (hw : c.original.bits = pre ++ [bit]) :
    ((List.finRange c.original.bits.length).flatMap
      (fun col => c.q6Moves col)).getLast? =
        some (plainImage c (q6Last pre bit)) := by
  rw [q6_flat (hcode := hcode) (hseed := hseed), hw,
    List.getLast?_map,
    word_snoc_last (simulator code hcode hseed) pre 0 .head bit]
  <;> simp only [Nat.zero_add, Option.map_some,
    Tile.Construction.Intake.Chain.frame, Tile.Construction.Passes.Lift.SemanticWord.last,
        plainImage, q6Last]

theorem q6_chain_source_seam (C : ℕ) (pre : List Bool) (bit : Bool)
    (hlen : pre.length = C + 1)
    (hdone : (Tile.Construction.Prefix.Transition.step (q6Run .head pre).2 bit).2 = .done) :
    SParent (q6Last pre bit) (chainStart C) := by
  refine ⟨ym, ?_, Tile.Construction.Prefix.WorkingReset.resetEntry, ?_, ?_⟩
  · rw [chainStart_pos]
    change Position.translate ym.step (pos (32 * ((C : ℤ) + 2) - 1) 2 0) =
      Position.translate (colOrigin pre.length) (pos 31 1 0)
    rw [hlen]
    funext axis
    fin_cases axis <;>
      simp [colOrigin, Position.translate_apply, Direction.step,
        AxisSign.coefficient, ym, pos] <;> ring
  · rw [chainStart_tile]
    exact Tile.Construction.Prefix.WorkingReset.head_receives
  · change Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.Station.forkTile true (q6Run .head pre).2 bit) yp =
      some Tile.Construction.Prefix.WorkingReset.resetEntry
    exact (Tile.Construction.Prefix.WorkingReset.completed_fork_head_bond
      (q6Run .head pre).2 bit hdone).trans
        Tile.Construction.Prefix.WorkingReset.head_receives

/-- Requested boundary 1: actual Q6 list to actual CHAIN list. -/
theorem q6_to_chain (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    ∃ a b : BMove,
      ((List.finRange c.original.bits.length).flatMap
        (fun col => c.q6Moves col)).getLast? = some a ∧
      c.chainMoves.head? = some b ∧ Link hcode hseed a b := by
  have hn : c.original.bits ≠ [] := by
    intro he
    have hl := original_length c
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  obtain ⟨pre, bit, hw⟩ := snoc_exists c.original.bits hn
  have hlen : pre.length = c.C + 1 := by
    have hl := original_length c
    rw [hw, List.length_append, List.length_singleton] at hl
    omega
  have hd := original_done c
  rw [hw, q6Run_append] at hd
  change (Tile.Construction.Prefix.Transition.step (q6Run .head pre).2 bit).2 = .done at hd
  refine ⟨plainImage c (q6Last pre bit), p5Image c (chainStart c.C),
    q6_last_of_snoc hcode hseed c pre bit hw, chain_head c, ?_⟩
  exact mixed_link hcode hseed c
    (q6_chain_source_seam c.C pre bit hlen hd)
    (walk_fixed c.side c.C c.M (chainStart c.C) (chainStart_mem c.C c.M))

/-- Only the row-zero head is inspected; no PROBE/reset chain is reproved. -/
theorem probe_zero_head (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    (c.probeMoves hcode hseed (0 : Fin (c.height + 1))).head? =
      some (p5Image c (exitT c.C c.M)) := by
  let S := simulator code hcode hseed
  let D := Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds 0
  let w := Tile.Construction.Probe.RowFrame.probeTail c.fields.ds 0
  let p := Position.translate (D.origin w.length)
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
      (pos (-1) 1 1))
  let pl : S.Placement :=
    ⟨p, Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head⟩
  have hstation : (D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head
      true w.length).head? = some pl := by
    rfl
  have hw : c.probeWord 0 = true :: w := by
    rfl
  have hraw : (D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).head? = some pl := by
    have hcons : D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head (true :: w) =
        D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head true w.length ++
          D.passSchedule S (Tile.Construction.Prefix.ProbeState.step .head true).2 w := rfl
    rw [hw, hcons, List.head?_append, hstation]
    rfl
  have hp : p = (exitT c.C c.M).1 := by
    rw [exit_pos]
    change Position.translate (D.origin w.length)
      (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
        (pos (-1) 1 1)) =
      pos (32 * ((c.C : ℤ) - c.M) - 1) 18 (-13)
    funext axis
    rw [Position.translate_apply, Position.translate_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases axis <;>
      simp [D, Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS,
          Tile.Construction.Passes.Driver.Driver.offset,
        Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
            Tile.Construction.Probe.RowFrame.rowOffset,
        Tile.Construction.Probe.RowFrame.rowParity, w, pos] <;> ring
  have ht : pl.tile = (p5Image c (exitT c.C c.M)).2 := by
    change Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side (exitT c.C c.M).2
    rw [exit_tile]
    change Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.FrameZero.Probe.repair
          (Tile.Construction.Probe.Lu.sourceLu false .head false)) =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.Probe.Lu.sourceLu false .head false)
    exact congrArg (Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side)
      (Tile.Construction.Probe.Lu.sourceLu_repair false .head false)
  have hm : (c.place pl.position, pl.tile) = p5Image c (exitT c.C c.M) :=
    Prod.ext (congrArg c.place hp) ht
  unfold ReceiverContext.probeMoves
  change ((D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).map
        (fun x : S.Placement => (c.place x.position, x.tile))).head? = _
  rw [List.head?_map, hraw]
  change some (c.place pl.position, pl.tile) = some (p5Image c (exitT c.C c.M))
  exact congrArg some hm

/-- Requested boundary 2: actual CHAIN last move to actual first PROBE move. -/
theorem chain_to_firstProbe (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    ∃ a b : BMove,
      c.chainMoves.getLast? = some a ∧
      (c.probeMoves hcode hseed (0 : Fin (c.height + 1))).head? = some b ∧
      Link hcode hseed a b := by
  obtain ⟨a, ha, hmem, hstep⟩ := walk_last_to_exit c.C c.M
  refine ⟨p5Image c a, p5Image c (exitT c.C c.M), ?_,
    probe_zero_head hcode hseed c, ?_⟩
  · rw [chainMoves_eq, List.getLast?_map, ha] <;> rfl
  · exact render_link (hcode := hcode) (hseed := hseed) c hstep
      (walk_fixed c.side c.C c.M a hmem) (exit_fixed c.side c.C c.M)

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Progress.CaseHeadNoClaim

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

/-- Serial nonempty blocks join through their actual last and first moves. -/
theorem chain_flatMap_succ {α : Type} {R : α → α → Prop} :
    ∀ (n : Nat) (g : Fin (n + 1) → List α),
      (∀ j, List.IsChain R (g j)) → (∀ j, g j ≠ []) →
      (∀ (j : Fin n) a b, (g j.castSucc).getLast? = some a →
        (g j.succ).head? = some b → R a b) →
      List.IsChain R ((List.finRange (n + 1)).flatMap g) ∧
        ((List.finRange (n + 1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, hc, _, _ => by simpa [List.finRange_succ] using hc 0
  | n + 1, g, hc, hne, hs => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := chain_flatMap_succ n (fun j => g j.succ) (fun j => hc j.succ)
      (fun j => hne j.succ) (fun j a b ha hb => by
        have h := hs j.succ a b
        have he : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
        rw [he] at h
        exact h ha hb)
    have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
    rw [hl] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n + 2))).head? = some y := by
      cases he : g (1 : Fin (n + 2)) with
      | nil => exact absurd he (hne _)
      | cons y tail => exact ⟨y, rfl⟩
    have hh : ((List.finRange (n + 1)).flatMap (fun j => g j.succ)).head? =
        (g (1 : Fin (n + 2))).head? := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.head?_append]
      have h01 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := Fin.ext (by simp)
      rw [h01, hy]
      rfl
    refine ⟨List.isChain_append.mpr ⟨hc 0, ih.1, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [Option.mem_def] at ha hb
      have h := hs 0 a b
      have h0 : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext (by simp)
      have h1 : (0 : Fin (n + 1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1] at h
      exact h ha (hh.symm.trans hb)
    · rw [List.getLast?_append, ih.2]
      cases he : (g (Fin.last (n + 1))).getLast? with
      | none => exact False.elim (hne _ (List.getLast?_eq_none_iff.mp he))
      | some a => rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A genuine context row ends in the continue or terminal state prescribed by its height. -/
theorem context_row_done (c : ReceiverContext code) (k : Nat) (hk : k ≤ c.height) :
    (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
      (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 =
      if k < c.height then .done false else .done true := by
  have hne : Tile.Construction.Probe.Word.rowWord c.fields.ds k ≠ [] := by
    intro he
    have hl := Tile.Construction.Probe.Word.rowWord_length c.fields.ds k
    rw [he] at hl
    exact c.fields.digits_nonempty (List.length_eq_zero_iff.mp hl.symm)
  have h := Tile.Construction.Probe.ForwardChain.lastPair_probeWord
      (Tile.Construction.Probe.Word.rowWord c.fields.ds k) hne
  change (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 = _ at h
  have hv := Tile.Construction.Probe.Word.rowWord_val c.fields.ds k (by
    rw [Tile.Construction.Intake.Sites.height_val c]
    exact hk)
  rw [Tile.Construction.Intake.Sites.height_val c] at hv
  by_cases hlt : k < c.height
  · rw [if_pos hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = false := by
      cases hb : (Tile.Construction.Probe.Word.decr true
          (Tile.Construction.Probe.Word.rowWord c.fields.ds k)).2
      · rfl
      · have hz := (Tile.Construction.Probe.Word.borrow_iff_zero _).mp hb
        omega
    exact h.trans (congrArg State.done hb)
  · rw [if_neg hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = true :=
      (Tile.Construction.Probe.Word.borrow_iff_zero _).mpr (by omega)
    exact h.trans (congrArg State.done hb)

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

theorem context_reset_last (c : ReceiverContext code) (row : Fin c.height) :
    (c.resetMoves hcode hseed row).getLast? = some (resetLast c row.val) := by
  rw [context_reset_eq, Tile.Construction.Reset.ForwardChain.reset_schedule_last]
  rfl

/-- The existing APEX links and claim link form the entire installed terminal bridge. -/
theorem apex_tail_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) (apexTail (hcode := hcode) (hseed := hseed) c) := by
  have hc : List.IsChain (Link hcode hseed) ((List.finRange 55).map (fun i =>
      (ReceiverRole.apex i : ReceiverRole hcode hseed c).move)) := by
    refine List.isChain_iff_getElem.mpr ?_
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange]
    exact Tile.Construction.Intake.ApexChain.apex_link c i hi
  exact Tile.Construction.Probe.StationChain.chain_join _ _ hc (List.isChain_singleton _)
    (Tile.Construction.Reset.ForwardChain.finMap_last 55 (by decide) _) rfl
    (Tile.Construction.Intake.ApexChain.claim_link c)

theorem intake_script_split (c : ReceiverContext code) :
    intakeScript hcode hseed c =
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) ++
        c.chainMoves ++
        ((List.range (c.height + 1)).flatMap (Tile.Construction.Intake.Sites.rowMoves hcode hseed
            c)) ++
        apexTail (hcode := hcode) (hseed := hseed) c := by
  unfold intakeScript
  rw [Tile.Construction.Intake.Sites.intakeRoles_eq]
  simp only [List.map_append, Tile.Construction.Intake.Sites.q6Roles_move]
  unfold Tile.Construction.Intake.Sites.p5Roles
  rw [List.map_append, Tile.Construction.Intake.Sites.map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move (fun _ => rfl),
      Tile.Construction.Intake.Sites.rows_move]
  simp only [Tile.Construction.Intake.Sites.apexRoles, List.map_map, List.map_cons, List.map_nil,
    apexTail, List.append_assoc, Function.comp_def]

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

/-- The terminal row's actual exit is the first APEX site and full tile. -/
theorem apex_zero_eq (c : ReceiverContext code) :
    (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move =
      (c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
          c.height)
        (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Intake.TailConcrete.apexTile c.side
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
              (Tile.Construction.Probe.RowFrame.rowParity c.height)) 0) := by
  apply Prod.ext
  · rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
    congr 1
    have hCnat : c.C + 2 = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      change receiverC code.tiles.length + 2 = _
      unfold receiverC
      exact Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    have hC : (c.C : Int) + 2 = Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
      unfold Tile.Construction.Chain.RetentionHome.Lz
      exact_mod_cast hCnat
    have hH : (c.height : Int) = Tile.Construction.Chain.RetentionHome.hz code.tiles.length := by
      change (receiverHeight code.tiles.length : Int) = _
      rw [Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      rfl
    have hN := Tile.Construction.Probe.RowFrame.tail_length_of_coupling c.M c.fields.ds
        c.fields.probe_length c.height
    funext a
    fin_cases a <;> simp [Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply,
      Tile.Checker.TreeStock.pos, Tile.Construction.Intake.TailConcrete.apexOff,
          hN] <;> push_cast <;> omega
  · rfl

theorem row_block_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    rowBlock (hcode := hcode) (hseed := hseed) c row =
      Tile.Construction.Intake.Sites.rowMoves hcode hseed c row.val := by
  unfold rowBlock Tile.Construction.Intake.Sites.rowMoves ReceiverContext.probeMoves
      ReceiverContext.resetMoves
  split_ifs <;> rfl

theorem row_block_head (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (rowBlock (hcode := hcode) (hseed := hseed) c row).head? = some (probeFirst c row.val) := by
  rw [rowBlock, List.head?_append, context_probe_head]
  rfl

theorem row_block_last_of_lt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (hr : row.val < c.height) :
    (rowBlock (hcode := hcode) (hseed := hseed) c row).getLast? = some (resetLast c row.val) := by
  rw [rowBlock, dif_pos hr, List.getLast?_append, context_reset_last]
  rfl

theorem row_block_last_final (c : ReceiverContext code) :
    (rowBlock (hcode := hcode) (hseed := hseed) c (Fin.last c.height)).getLast? =
      some (probeLast c c.height) := by
  rw [rowBlock, dif_neg (by simp), List.append_nil, context_probe_last]
  rfl

theorem row_blocks_eq (c : ReceiverContext code) :
    (List.finRange (c.height + 1)).flatMap (rowBlock (hcode := hcode) (hseed := hseed) c) =
      (List.range (c.height + 1)).flatMap (Tile.Construction.Intake.Sites.rowMoves hcode hseed
          c) := by
  calc
    _ = (List.finRange (c.height + 1)).flatMap
        (fun row => Tile.Construction.Intake.Sites.rowMoves hcode hseed c row.val) := by
      congr 1
      funext row
      exact row_block_eq c row
    _ = _ := Tile.Construction.Intake.Sites.finRange_flatMap _ _

theorem probe_to_reset (c : ReceiverContext code) (k : Nat) (hk : k < c.height) :
    Link hcode hseed (probeLast c k) (resetFirst c k) := by
  have hq := context_row_done c k (Nat.le_of_lt hk)
  rw [if_pos hk] at hq
  exact Tile.Construction.Reset.ProbeResetSeams.done_false_to_tail c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
        (Tile.Construction.Probe.RowFrame.rowParity k)
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2 hq

theorem reset_to_probe (c : ReceiverContext code) (k : Nat) :
    Link hcode hseed (resetLast c k) (probeFirst c (k + 1)) := by
  rw [probe_first_succ]
  exact Tile.Construction.Reset.ProbeResetSeams.head50_to_flipped_lu c
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
      (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
        (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
    (Tile.Construction.Probe.RowFrame.rowParity k)

theorem probe_to_apex (c : ReceiverContext code) :
    Link hcode hseed (probeLast c c.height)
      (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move := by
  have hq := context_row_done c c.height (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at hq
  rw [apex_zero_eq]
  exact Tile.Construction.Reset.ProbeResetSeams.done_true_to_apex c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds c.height)
        (Tile.Construction.Probe.RowFrame.rowParity c.height)
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord c.height).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord c.height).tail).2 hq

theorem intake_chain_of_parts (c : ReceiverContext code)
    (hstart : ∃ a b,
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)).getLast? =
          some a ∧
      c.chainMoves.head? = some b ∧ Link hcode hseed a b)
    (hnext : ∃ a, c.chainMoves.getLast? = some a ∧ Link hcode hseed a (probeFirst c 0))
    (hreset : ∀ k, k < c.height → Link hcode hseed (probeLast c k) (resetFirst c k))
    (hrestart : ∀ k, k < c.height → Link hcode hseed (resetLast c k) (probeFirst c (k + 1)))
    (hfinal : Link hcode hseed (probeLast c c.height)
      (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move) :
    List.IsChain (Link hcode hseed) (intakeScript hcode hseed c) := by
  have hrow (row : Fin (c.height + 1)) :
      List.IsChain (Link hcode hseed) (rowBlock (hcode := hcode) (hseed := hseed) c row) := by
    unfold rowBlock
    by_cases hr : row.val < c.height
    · rw [dif_pos hr]
      exact Tile.Construction.Probe.StationChain.chain_join _ _
        (Tile.Construction.Reset.ForwardChain.context_probe_chain c row)
        (Tile.Construction.Reset.ForwardChain.context_reset_chain c ⟨row.val, hr⟩)
        (context_probe_last c row) (context_reset_head c ⟨row.val, hr⟩) (hreset row.val hr)
    · rw [dif_neg hr, List.append_nil]
      exact Tile.Construction.Reset.ForwardChain.context_probe_chain c row
  have hne (row : Fin (c.height + 1)) :
      rowBlock (hcode := hcode) (hseed := hseed) c row ≠ [] := by
    intro he
    have hh := row_block_head (hcode := hcode) (hseed := hseed) c row
    rw [he] at hh
    cases hh
  have hrows := chain_flatMap_succ c.height
    (rowBlock (hcode := hcode) (hseed := hseed) c) hrow hne (by
      intro j a b ha hb
      rw [row_block_last_of_lt c j.castSucc j.isLt, Option.some.injEq] at ha
      rw [row_block_head, Option.some.injEq] at hb
      subst a b
      exact hrestart j.val j.isLt)
  have hhead : ((List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).head? = some (probeFirst c 0) := by
    rw [List.finRange_succ, List.flatMap_cons, List.head?_append, row_block_head]
    rfl
  have hlast : ((List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).getLast? =
      some (probeLast c c.height) := hrows.2.trans (row_block_last_final c)
  obtain ⟨a, halast, hanext⟩ := hnext
  have hcr := Tile.Construction.Probe.StationChain.chain_join _ _
    (Tile.Construction.Chain.Render.chain_chain c) hrows.1 halast hhead hanext
  obtain ⟨a, b, ha, hb, hab⟩ := hstart
  have hcrhead : (c.chainMoves ++ (List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).head? = some b := by
    rw [List.head?_append, hb]
    rfl
  have hqcr := Tile.Construction.Probe.StationChain.chain_join _ _ (q6_chain c) hcr ha hcrhead hab
  have hqcrlast : (((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) ++
      (c.chainMoves ++ (List.finRange (c.height + 1)).flatMap
        (rowBlock (hcode := hcode) (hseed := hseed) c))).getLast? =
      some (probeLast c c.height) := by
    rw [List.getLast?_append, List.getLast?_append, hlast]
    rfl
  have hapexhead : (apexTail (hcode := hcode) (hseed := hseed) c).head? =
      some (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move := by
    unfold apexTail
    rw [List.head?_append, Tile.Construction.Reset.ForwardChain.finMap_head 55 (by decide)]
    rfl
  have hall := Tile.Construction.Probe.StationChain.chain_join _ _ hqcr (apex_tail_chain c)
    hqcrlast hapexhead hfinal
  rw [intake_script_split, ← row_blocks_eq]
  simpa only [List.append_assoc] using hall

/-- The complete actual intake script is serial, through every family boundary. -/
theorem intake_chain_proof (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) (intakeScript hcode hseed c) := by
  refine intake_chain_of_parts c
    (Tile.Construction.Intake.ForwardBoundaries.q6_to_chain hcode hseed c) ?_
    (probe_to_reset c) (fun k _ => reset_to_probe c k) (probe_to_apex c)
  obtain ⟨a, b, ha, hb, hlink⟩ :=
    Tile.Construction.Intake.ForwardBoundaries.chain_to_firstProbe hcode hseed c
  rw [context_probe_head, Option.some.injEq] at hb
  rw [← hb] at hlink
  exact ⟨a, ha, hlink⟩

end

end Tile.Construction.Intake.Parents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.Parents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Intake.Chain in
open Tile.Construction.Chain.Render in
open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Intake.Chain in
open Tile.Construction.Progress.CaseHeadNoClaim in
open Tile.Construction.Prefix.ProbeState (State step) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code),
    List.IsChain (Link hcode hseed) (intakeScript hcode hseed c) :=
  @Tile.Construction.Intake.Parents.intake_chain_proof
end
