-- Prove2me | solution 1 for Tile.Construction.Probe.EntryCover.probe_zero_point
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:50:29.624495+00:00
-- url     : https://prove2.me/submissions/458e5ee0-892a-47b8-9e71-4053786002aa

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
import Theorems.hex_ce.hex_a2.Thm_Tile_Construction_Probe_EntryCover_q6_role_of_delivered
import Theorems.hex_02.hex_73.Thm_Tile_Construction_Prefix_PrefixReader_stationSides_parts
import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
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
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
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
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Logic.Function.Basic
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Finset.SDiff
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Init.Ext
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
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
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

end Tile.Geometry.Segments



end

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

/-- Every delivered word in the stated grammar completes the real Q6SER
driver.  This supplies the row-completion premise to the physical producer
without restricting any counter width, digit value, BODY list or probe list. -/
theorem deliveredWord_done (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    qdone (qrun qInitial (deliveredWord d0 d1 m c fs body ds)).2 = true := by
  rw [deliveredWord_split, qrun_append_state, qrun_append_state,
    prefix_state d0 d1 m c fs hfs body, body_separator_state, probeTail_state]
  rfl

/-- The explicit trigger suffix has three remaining separator bits, six bits
per probe digit, and twelve final separator/end bits. -/
theorem triggerSuffix_length (ds : List Bool) :
    (triggerSuffix ds).length = 15 + 6 * ds.length := by
  simp only [triggerSuffix, probeTail, List.length_append, probeBits_length,
    sepSym, endSym, List.length_cons, List.length_nil]
  omega

end Tile.Construction.Prefix.ReaderTriggerWord



end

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

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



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

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

/-- Every station of a row reads one symbol of the word at its own suffix. -/
theorem mem_stations (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : ∃ pre, w = pre ++ t.2.1 :: t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨[], rfl⟩
      · obtain ⟨pre, hpre⟩ := ih (D.step s b) ht
        exact ⟨b :: pre, by rw [hpre]; rfl⟩

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Prefix.ProbeTailCellSim
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- `listUnion` over a mapped list. -/
theorem listUnion_map {α α' β : Type*} [DecidableEq β] (l : List α) (g : α → α')
    (f : α' → Finset β) : listUnion (l.map g) f = listUnion l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [listUnion, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih]
      rfl

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The stations of the simulating pass are the mapped stations. -/
theorem stations_eq (q : N.State) (w : List Bool) :
    S.stations (C.state q) w =
      (N.stations q w).map (fun t => (C.state t.1, t.2.1, t.2.2)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.stations_cons, Driver.stations_cons, List.map_cons, ← C.step q b,
        ih (N.step q b)]

/-- The declared occupied needs of a row agree. -/
theorem cutOccupied_eq (q : N.State) (b : Bool) (w : List Bool) :
    S.cutOccupied (C.state q) b w = N.cutOccupied q b w := by
  unfold Driver.cutOccupied
  rw [C.stations_eq, listUnion_map, C.parent, C.origin_eq]
  congr 1
  unfold listUnion
  apply congrArg (fun f => List.foldr f ∅ (N.stations q (b :: w)))
  funext t s
  simp only [Function.comp_def, C.carried, C.origin_eq]

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.StationGeometryCells
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationGeometryCells

open Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.PrefixStructuralReader (Role readerPos)

open Tile.Construction.Passes.Lift.SemanticGeometry (positions store returning double marker backwrite guide)

/-- **The seven numeric Q6SER geometries are source station paths**: a property of every
station path holds for every numeric geometry. Only geometry `4`, the trigger, has the
BACKWRITE link. -/
theorem qgeom_cases (P : List (Position 3) → Prop) (g : Fin 7)
    (h : ∀ b w tail trigger : Bool, (trigger = true → (g : ℕ) = 4) →
      P (positions b w tail trigger)) :
    P (Q6serGen.qgeom g) := by
  fin_cases g
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 0)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 1)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 2)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false true
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 3)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · change P (Q6serGen.qgeom 4)
    rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
    exact h _ _ _ _ (fun _ => Eq.refl 4)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    change P (Q6serGen.qgeom 5)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
    simp only [↓reduceIte] at e
    change P (Q6serGen.qgeom 6)
    rw [← e]
    exact h _ _ _ _ (fun ht => nomatch ht)

/-- The guide passes through `(31, 8, 6)`, its forty-first cell after LO. -/
theorem guide_cell_mem (b w tail trigger : Bool) : pos 31 8 6 ∈ positions b w tail trigger := by
  have h40 : Tile.Construction.Prefix.Guide.thisPoint (40 : Fin 63) = (31, 8, 6) := by decide
  have hg : pos 31 8 6 ∈ guide :=
    List.mem_map.mpr ⟨40, List.mem_finRange _, by simp only [h40]⟩
  simp only [positions, List.mem_append, hg, or_true, true_or]

/-- The marker of a tail station passes through `(-3, 18, -16)`, its forty-third cell. -/
theorem marker_cell_mem (b w trigger : Bool) : pos (-3) 18 (-16) ∈ positions b w true trigger := by
  have h42 : Tile.Construction.Prefix.Tail.markerPoint (42 : Fin 90) = (-3, 18, -16) := by decide
  have hm : pos (-3) 18 (-16) ∈ marker :=
    List.mem_map.mpr ⟨42, List.mem_finRange _, by simp only [h42]⟩
  simp only [positions, ↓reduceIte, List.mem_append, hm, or_true, true_or]

/-- The BACKWRITE link is its source path, read in order. -/
theorem backwrite_eq_map :
    backwrite = Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q =>
        pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [backwrite, Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [backwrite, Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- A cell of the BACKWRITE source path is a cell of the trigger station path. -/
theorem backwrite_index_mem (b w tail : Bool) (k : Nat) {x y z : ℤ}
    (h : Tile.Construction.Prefix.Backwrite.backwritePoints[k]? = some (x, y, z)) :
    pos x y z ∈ positions b w tail true := by
  have hp : ((x, y, z) : ℤ × ℤ × ℤ) ∈ Tile.Construction.Prefix.Backwrite.backwritePoints :=
    List.mem_iff_getElem?.mpr ⟨k, h⟩
  have hm : pos x y z ∈ backwrite := by
    rw [backwrite_eq_map]
    exact List.mem_map.mpr ⟨_, hp, Eq.refl _⟩
  simp only [positions, ↓reduceIte, List.mem_append, hm, or_true, true_or]

end Tile.Construction.Prefix.StationGeometryCells



end

-- source: Tile.Construction.Prefix.PrefixReader
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixReader

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (qrun)

/-- **A station writes its output bit.**  The station read in state `s` with
bit `b` occupies the next generation's cell of the written bit `(qdelta s b).1`
(the working row) and not the cell of the other bit; a tail station also
occupies the probe-row cell (14 below) of the written bit and not the other
one. -/
theorem q6ser_writes (s : QState) (b : Bool) :
    nextReadGuard (qdelta s b).1 ∈ (localMoves s b).map Prod.fst ∧
    nextReadGuard (!(qdelta s b).1) ∉ (localMoves s b).map Prod.fst ∧
    (qcls s b = 1 →
      probeStore (qdelta s b).1 ∈ (localMoves s b).map Prod.fst ∧
      probeStore (!(qdelta s b).1) ∉ (localMoves s b).map Prod.fst) := by
  have hw := (stationSides_parts s b).2.2.2.2.2.2
  have hlen := (stationSides_parts s b).2.2.2.2.2.1
  have hgeom : (localMoves s b).map Prod.fst = qgeom (qgeoOf s b) := by
    rw [localMoves_fst]
    unfold qtemplate
    rw [List.map_fst_zip (le_of_eq hlen)]
  rw [hgeom]
  unfold qwriteOK at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  refine ⟨h1, h2, ?_⟩
  intro hc
  rcases h3 with h | h
  · exact absurd hc h
  · exact h

end

end Tile.Construction.Prefix.PrefixReader



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

/-- Moving a template cell between columns. -/
theorem cp_shift (c d x y z x' : ℤ) (h : 32 * c + x = 32 * d + x') :
    cp c (x, y, z) = cp d (x', y, z) := by
  show cellPos (32 * c + x, 0 + y, 0 + z) = cellPos (32 * d + x', 0 + y, 0 + z)
  rw [h]

theorem guides_inv : ∀ (k : ℕ) (c : Cell), c ∈ guides k →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ c = addCell (col (j : ℤ)) (bCell .guide)
  | 0, _, h => by simp [guides] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := guides_inv k c h
        exact ⟨j, h1, by omega, rfl⟩

theorem marks_inv (top : ℤ) : ∀ (k : ℕ) (c : Cell), c ∈ marks top k →
    ∃ j : ℕ, j < k ∧ c = addCell (col (top - j)) (bCell .mark)
  | 0, _, h => by simp [marks] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := marks_inv top k c h
        exact ⟨j, by omega, rfl⟩

theorem blockers_inv {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    ∃ b a, RB n m b a ∧ c = addCell (col a) (bCell b) := by
  simp only [blockers, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h | h
  · exact ⟨.qfork, _, rfl, rfl⟩
  · exact ⟨.drp, _, rfl, rfl⟩
  · exact ⟨.bw, _, rfl, rfl⟩
  · obtain ⟨j, h1, h2, rfl⟩ := guides_inv _ _ h
    exact ⟨.guide, _, ⟨by omega, by omega⟩, rfl⟩
  · obtain ⟨j, h1, rfl⟩ := marks_inv _ _ _ h
    exact ⟨.mark, _, ⟨by omega, by omega⟩, rfl⟩

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment polyFrom polyline polyline_cons_cons)

theorem indexed_last (f : ℕ → Pt) (n : ℕ) :
    (f 0 :: (List.range n).map (fun i => f (i + 1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i + 1)) = (List.range (n + 1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

theorem step_endpoint (a b : ℤ) :
    a + (if 0 < b - a then 1 else -1) * ((b - a).natAbs : ℤ) = b := by
  by_cases hp : 0 < b - a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    omega

/-- An axis segment between aligned corners ends at the second corner. -/
theorem segment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * (i : ℤ), a.2.1, a.2.2))
      (b.1 - a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * (i : ℤ), a.2.2))
        (b.2.1 - a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * (i : ℤ)))
        (b.2.2 - a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

/-- **Every corner of an aligned corner list is a cell of its polyline.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, AllAligned xs → ∀ c ∈ xs, c ∈ polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := h
    have hb : b ∈ a :: axisSegment a b := List.mem_of_getLast? (segment_last a b hab)
    have hpl : polyline (b :: rest) = b :: (polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    rw [polyline_cons_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ List.mem_cons_self
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-- Consecutive turning points of every chain template are aligned. -/
theorem chainTurns_aligned (k : CKind) : AllAligned (chainTurns k) := by
  cases k <;> simp [chainTurns, AllAligned, Aligned]

/-- **A turning point of a chain template is a template cell.** -/
theorem turn_mem_cellsK {k : CKind} {x : Pt} (h : x ∈ chainTurns k) : x ∈ cellsK k := by
  rw [cellsK_poly]
  exact corner_mem_polyline _ (chainTurns_aligned k) x h

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Prefix.ReaderBackwriteProducer
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.ReaderWord (qrun)

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

@[simp] theorem _root_.Tile.Checker.FiniteSingletonTrace.Move.toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) : (Move.toPlacement S move).position = move.1 := rfl
@[simp] theorem _root_.Tile.Checker.FiniteSingletonTrace.Move.toPlacement_tile (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) : (Move.toPlacement S move).tile = move.2 := rfl

/-- **Template cells are placed at their station.**  For a station `t` of the
row `w` read from `s` (entered state, symbol, remaining suffix), every cell of
its template is placed, in the pass schedule of the row, translated to the
origin of the station with `t.2.2.length` symbols still to read. -/
theorem passSchedule_station_hits (D : Driver d Label) (S : System d Label) :
    ∀ (w : List Bool) (s : D.State) (t : D.State × Bool × List Bool),
      t ∈ D.stations s w → ∀ c ∈ (D.template t.1 t.2.1).map Prod.fst,
        ∃ pl ∈ D.passSchedule S s w,
          pl.position = Position.translate (D.origin t.2.2.length) c := by
  intro w
  induction w with
  | nil => intro s t ht; simp at ht
  | cons b w ih =>
      intro s t ht c hc
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons]
      rcases ht with rfl | ht
      · obtain ⟨m, hm, hmc⟩ := List.mem_map.mp hc
        refine ⟨Move.toPlacement S (translateMove (D.origin w.length) m),
          List.mem_append_left _ ?_, ?_⟩
        · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
            Tile.Construction.Passes.Driver.Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]
      · obtain ⟨pl, hmem, hpos⟩ := ih (D.step s b) t ht c hc
        exact ⟨pl, List.mem_append_right _ hmem, hpos⟩

end Hits

end Tile.Construction.Prefix.ReaderBackwriteProducer



end

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Prefix.ReaderTriggerRead
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerRead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderBackwriteProducer

/-- A station reached after reading a prefix is also a station of the complete
word, with exactly the same remaining suffix. Induction advances the entry state
through the prefix using the actual Q6SER transition table. -/
theorem station_after_prefix (pre rest : List Bool) (s : QState)
    (t : QState × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations (qrun s pre).2 rest) :
    t ∈ q6serDriver.stations s (pre ++ rest) := by
  induction pre generalizing s with
  | nil => exact ht
  | cons b pre ih =>
      exact List.mem_cons_of_mem _ (ih (qdelta s b).2 ht)

/-- The third bit of an unmarked separator read in BODY is the trigger bit.
The suffix is the separator's remaining `100`, followed by the untouched tail. -/
theorem tail_separator_trigger (rest : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, [true, false, false] ++ rest) ∈
      q6serDriver.stations qBody (sepSym false ++ rest) := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every delivered word in the ABI reads the BACKWRITE trigger, with the
explicit suffix `triggerSuffix ds`. The only shape constraint is that the first
counter is followed by fourteen further counters; widths and digits are free. -/
theorem delivered_trigger_read (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    ((.q_BODY_15_0_p00 : QState), false, triggerSuffix ds) ∈
      q6serDriver.stations qInitial (deliveredWord d0 d1 m c fs body ds) := by
  rw [deliveredWord_split, List.append_assoc]
  apply station_after_prefix
  rw [prefix_state d0 d1 m c fs hfs body]
  exact tail_separator_trigger (probeTail ds)

end Tile.Construction.Prefix.ReaderTriggerRead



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

/-- The chain parameter is fixed by the value-field length on the intended
machine domain; it is not an independent row-width parameter. -/
theorem coupling_iff (m : ℕ) (ds : List Bool) :
    (probeWord (rowWord ds 0)).length = m + 2 ↔ m = 6 * ds.length + 17 := by
  rw [probeRow_length]
  omega

/-- Row zero agrees with the existing corrected chain entry frame. -/
theorem rowOffset_zero (n m : ℕ) (ds : List Bool) :
    rowOffset n m ds 0 = probe0Offset n m (probeTail ds 0) := by
  simp [rowOffset, probe0Offset]

/-- Template translation leaves the station-origin function unchanged. -/
theorem rowDriver_origin (n m : ℕ) (ds : List Bool) (k j : ℕ) :
    (rowDriver n m ds k).origin j = (probeDriver (rowParity k)).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.LedgerSeamData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerSeamData

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.Probe

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Passes.Declared (mem_listUnion)

open Tile.Checker.FiniteSingletonTrace (translateMove)

/-- The terminal chain piece writes the cap cell in its own column frame: it is a turning point
of the TC template. -/
theorem tc_cap_mem : ((31, 18, -13) : Cell) ∈ cellsK .TC :=
  Tile.Construction.Chain.TemplateBoxes.turn_mem_cellsK (by simp [chainTurns])

/-- Under the length coupling, the terminal piece at column `n + 1` writes
exactly the final station's occupied exit guard. The tail `w` has `m + 1`
bits, so the complete row has `m + 2` stations. -/
theorem tc_cap_eq_probe_final_guard (n m : ℕ) (w : List Bool)
    (hlen : w.length = m + 1) :
    cp ((n : ℤ) + 1) (31, 18, -13) =
      Position.translate (probe0Offset n m w) (pos 31 1 1) := by
  funext i
  fin_cases i <;>
    simp [cp, cellPos, addCell, col, probe0Offset, hlen,
      Position.translate_apply, pos, Nat.cast_add, Nat.cast_one] <;> ring

end Tile.Construction.Probe.LedgerSeamData



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- Membership transport with the station element type fixed explicitly.
This avoids simplifying the dependent `Driver.State` projection. -/
theorem mem_offset_stations_iff (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool) :
    t ∈ (D.offset v).stations s w ↔ t ∈ D.stations s w := by
  exact Iff.of_eq (congrArg (fun xs : List (D.State × Bool × List Bool) => t ∈ xs)
    (offset_stations D v s w))

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Probe.LedgerChainSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Every TC endpoint occurs at the end of its Q-tail, for arbitrary length. -/
theorem tc_mem_qtail (c : ℤ) (k : ℕ) : (.TC, c + k - 1) ∈ qtail c k := by
  induction k generalizing c with
  | zero => simp [qtail]
  | succ k ih =>
    have he : c + ((k + 1 : ℕ) : ℤ) - 1 = (c + 1) + k - 1 := by omega
    rw [qtail, he]
    exact List.mem_cons_of_mem _ (ih (c + 1))

/-- Every HS endpoint occurs at the end of its W-tail. -/
theorem hs_mem_wtail (c : ℤ) (k : ℕ) : (.HS, c - k) ∈ wtail c k := by
  induction k generalizing c with
  | zero => simp [wtail]
  | succ k ih =>
    have he : c - ((k + 1 : ℕ) : ℤ) = (c - 1) - k := by omega
    rw [wtail, he]
    exact List.mem_cons_of_mem _ (ih (c - 1))

/-- W pieces fill every integer column in the seal interval. -/
theorem w_mem_wtail (c a : ℤ) (k : ℕ) (hlo : c - k ≤ a) (hhi : a ≤ c) :
    (.W, a) ∈ wtail c k := by
  induction k generalizing c a with
  | zero => have h : a = c := by omega
            subst a
            simp [wtail]
  | succ k ih =>
    by_cases h : a = c
    · subst a; simp [wtail]
    · rw [wtail]
      exact List.mem_cons_of_mem _ (ih (c - 1) a (by omega) (by omega))

/-- Template membership in any actual piece gives a chain must-write cell. -/
theorem piece_cell_written {n m : ℕ} {x : CKind × ℤ}
    (hx : x ∈ writePieces n m) {c : Cell} (hc : c ∈ cellsK x.1) :
    cp x.2 c ∈ (chainEffect n m).mustWrite := by
  apply List.mem_toFinset.mpr
  change cp x.2 c ∈ (route (writePieces n m)).map Prod.fst
  have hpm : cp x.2 c ∈ (pm x).map Prod.fst := by
    rw [pm_fst]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have lift : ∀ pieces : List (CKind × ℤ), x ∈ pieces →
      cp x.2 c ∈ (route pieces).map Prod.fst := by
    intro pieces
    induction pieces with
    | nil => intro hx; simp at hx
    | cons y ys ih =>
      intro hx
      rw [show route (y :: ys) = pm y ++ route ys from rfl, List.map_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hpm
      · exact Or.inr (ih hx)
  exact lift _ hx

/-- TC writes the cap at column `n+1`; it is an occupied requirement. -/
theorem chain_cap_written (n m : ℕ) :
    cp ((n : ℤ) + 1) (31, 18, -13) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.TC, (n : ℤ) + 1))
  · have ht : (.TC, (n : ℤ) + 1) ∈ qtail 2 n := by
      convert tc_mem_qtail 2 n using 1 <;> congr 1 <;> omega
    simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
  · exact Tile.Construction.Probe.LedgerSeamData.tc_cap_mem

/-- HS writes the parent beneath the first probe LU. -/
theorem chain_parent_written (n m : ℕ) :
    cp ((n : ℤ) - m) (-1, 18, -14) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.HS, (n : ℤ) - m))
  · simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (hs_mem_wtail n m))))
  · change (-1, 18, -14) ∈ cellsK .HS
    decide +kernel

/-- Every W column writes the corresponding nonfinal probe exit guard. -/
theorem chain_nonfinal_guard_written (n m : ℕ) (a : ℤ)
    (hlo : (n : ℤ) - m ≤ a) (hhi : a ≤ n) :
    cp a (31, 19, -14) ∈ (chainEffect n m).mustWrite := by
  apply piece_cell_written (x := (.W, a))
  · simp only [writePieces, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (w_mem_wtail n a m hlo hhi))))
  · change (31, 19, -14) ∈ cellsK .W
    decide +kernel

/-- The cap producer in the public row frame, under the machine coupling. -/
theorem row0_cap_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) :
    Position.translate (rowOffset n m ds 0) (pos 31 1 1) ∈ (chainEffect n m).mustWrite := by
  rw [rowOffset_zero, ← Tile.Construction.Probe.LedgerSeamData.tc_cap_eq_probe_final_guard n m _
    (tail_length_of_coupling m ds hlen 0)]
  exact chain_cap_written n m

/-- The parent producer in the public row frame. -/
theorem row0_parent_written (n m : ℕ) (ds : List Bool) :
    Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin (probeTail ds 0).length) (pos (-1) 1 0))
      ∈ (chainEffect n m).mustWrite := by
  have he : Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin (probeTail ds 0).length) (pos (-1) 1 0)) =
      cp ((n : ℤ) - m) (-1, 18, -14) := by
    funext i
    fin_cases i <;> simp [rowOffset, Tile.Construction.Passes.Driver.Driver.origin_apply,
        probeDriver,
      Position.translate_apply, cp, cellPos, col, addCell, pos] <;> ring
  rw [he]
  exact chain_parent_written n m

/-- The nonfinal-guard producer for every nonzero suffix in row zero. -/
theorem row0_nonfinal_guard_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (j : ℕ)
    (hj0 : 1 ≤ j) (hj1 : j ≤ (probeTail ds 0).length) :
    Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin j) (pos 31 2 0))
      ∈ (chainEffect n m).mustWrite := by
  have he : Position.translate (rowOffset n m ds 0)
      (Position.translate ((probeDriver .even).origin j) (pos 31 2 0)) =
      cp ((n : ℤ) + 1 - j) (31, 19, -14) := by
    rw [rowOffset_of_coupling n m ds hlen 0]
    funext i
    fin_cases i <;> simp [Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver,
      Position.translate_apply, cp, cellPos, col, addCell, pos] <;> ring
  rw [he]
  rw [tail_length_of_coupling m ds hlen 0] at hj1
  exact chain_nonfinal_guard_written n m _ (by omega) (by omega)

/-- Every occupied need of the first cut is either an explicit initial input
read guard or a must-write of the chain. No frontier/vacancy fact is assumed. -/
theorem first_occupied_initial_or_written (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3)
    (hq : q ∈ (rowDriver n m ds 0).cutOccupied pInitial true (probeTail ds 0)) :
    q ∈ initialReadCells n m ds ∨ q ∈ (chainEffect n m).mustWrite := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change v ∈ {readGuard t.2.1, exitGuard t.2.2.isEmpty} at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · left
      apply mem_listUnion.mpr
      refine ⟨t, ht, ?_⟩
      rw [Finset.mem_singleton]
      change Position.translate ((rowDriver n m ds 0).origin t.2.2.length)
        (Position.translate (rowOffset n m ds 0) (readGuard t.2.1)) = _
      rw [rowDriver_origin, Position.translate_commute]
      rfl
    · right
      have hlt := (rowDriver n m ds 0).stations_length_lt pInitial
        (true :: probeTail ds 0) t ht
      have hj : t.2.2.length ≤ (probeTail ds 0).length := by
        simp only [List.length_cons] at hlt
        omega
      have hguard : Position.translate (rowOffset n m ds 0)
          (Position.translate ((probeDriver .even).origin t.2.2.length)
            (exitGuard t.2.2.isEmpty)) ∈ (chainEffect n m).mustWrite := by
        cases hw : t.2.2 with
        | nil =>
          simpa [hw, exitGuard, Tile.Construction.Passes.Driver.Driver.origin_zero, translate_zero]
              using row0_cap_written n m ds hlen
        | cons b w =>
          have hbound : w.length + 1 ≤ (probeTail ds 0).length := by simpa [hw] using hj
          simpa [hw, exitGuard] using
            row0_nonfinal_guard_written n m ds hlen (w.length + 1) (by omega) hbound
      change Position.translate ((rowDriver n m ds 0).origin t.2.2.length)
        (Position.translate (rowOffset n m ds 0) (exitGuard t.2.2.isEmpty)) ∈ _
      rw [rowDriver_origin, Position.translate_commute]
      exact hguard
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change v ∈ {pos (-1) 1 0} at hv
    have hv' := Finset.mem_singleton.mp hv
    subst v
    right
    change Position.translate ((rowDriver n m ds 0).origin (probeTail ds 0).length)
      (Position.translate (rowOffset n m ds 0) (pos (-1) 1 0)) ∈ _
    rw [rowDriver_origin, Position.translate_commute]
    exact row0_parent_written n m ds

end Tile.Construction.Probe.LedgerChainSeparation



end

-- source: Tile.Construction.Prefix.ReaderRetFrame
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderTriggerWord Tile.Construction.Prefix.ReaderTriggerRead

open Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowTransport

/-- The delivered trigger leaves two fewer unread bits than the chain width.
The suffix is the separator's remaining 100 plus the delivered probe tail. -/
theorem triggerSuffix_length_add_two (M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    (triggerSuffix ds).length + 2 = M := by
  have hM := (coupling_iff M ds).mp hlen
  rw [triggerSuffix_length]
  omega

end Tile.Construction.Prefix.ReaderRetFrame



end

-- source: Tile.Construction.Prefix.ReaderChainMaterial
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainMaterial

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts q6ser_writes)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderTriggerRead (delivered_trigger_read)

open Tile.Construction.Prefix.ReaderBackwriteProducer (passSchedule_station_hits backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowTransport (shiftPlacement offset_passSchedule mem_offset_stations_iff)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity rowOffset_of_coupling tail_length_of_coupling rowDriver_origin)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (initialReadCells frameCell)

open Tile.Construction.Probe.RowsAllCuts (resetHeadGuard initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- The station template's positions are its shared geometry. -/
theorem qgeom_eq (s : QState) (b : Bool) :
    (localMoves s b).map Prod.fst = qgeom (qgeoOf s b) := by
  have hlen := (Tile.Construction.Prefix.PrefixReader.stationSides_parts s b).2.2.2.2.2.1
  rw [localMoves_fst]
  unfold qtemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- Station `j` of the Q6SER row sits at column `C+1-j` of the chain frame. -/
theorem q_station_frame (C j : ℕ) (p : Position 3) :
    Position.translate (qFrame C) (Position.translate (q6serDriver.origin j) p) =
      cp ((C : ℤ) + 1 - j) (posCell p) := by
  funext i
  fin_cases i <;>
    simp [qFrame, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
        q6serDriver, cp,
      cellPos, addCell, col, posCell, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- Every geometry cell of every station is written, at the station's column. -/
theorem qSchedule_hit (S : System 3 Label) (C : ℕ) (w : List Bool)
    (t : QState × Bool × List Bool) (ht : t ∈ q6serDriver.stations qInitial w)
    (p : Position 3) (hp : p ∈ qgeom (qgeoOf t.1 t.2.1)) :
    ∃ pl ∈ qSchedule S C w, pl.position = cp ((C : ℤ) + 1 - t.2.2.length) (posCell p) := by
  obtain ⟨pl, hpl, hpos⟩ := passSchedule_station_hits q6serDriver S w qInitial t ht p
    (by change p ∈ (localMoves t.1 t.2.1).map Prod.fst; rw [qgeom_eq]; exact hp)
  refine ⟨shiftPlacement S (qFrame C) pl, ?_, ?_⟩
  · unfold qSchedule qDriver
    rw [offset_passSchedule]
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · change Position.translate (qFrame C) pl.position = _
    rw [hpos]
    exact q_station_frame C _ _

section Stations

variable {d : ℕ} {L : Type*} [DecidableEq L] (D : Driver d L)

/-- A station's symbol and unread suffix form a suffix of the row. -/
theorem stations_suffix (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) : (t.2.1 :: t.2.2) <:+ w := by
  obtain ⟨pre, h⟩ := D.mem_stations s w t ht
  exact ⟨pre, h.symm⟩

/-- Two stations of a row with the same unread length are equal. -/
theorem stations_unique (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlen : t.2.2.length = t'.2.2.length) : t = t' := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · rfl
      · have := D.stations_length_lt _ _ _ ht'
        simp only at hlen
        omega
      · have := D.stations_length_lt _ _ _ ht
        simp only at hlen
        omega
      · exact ih _ ht ht'

/-- A station with a shorter unread suffix is read after `t`. -/
theorem stations_later (s : D.State) (w : List Bool) (t t' : D.State × Bool × List Bool)
    (ht : t ∈ D.stations s w) (ht' : t' ∈ D.stations s w)
    (hlt : t'.2.2.length < t.2.2.length) : t' ∈ D.stations (D.step t.1 t.2.1) t.2.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht ht'
      rcases ht with rfl | ht
      · rcases ht' with rfl | ht'
        · simp at hlt
        · exact ht'
      · rcases ht' with rfl | ht'
        · have := D.stations_length_lt _ _ _ ht
          simp only at hlt
          omega
        · exact ih _ ht ht'

/-- Every unread length below the row length has its station. -/
theorem stations_exists (s : D.State) (w : List Bool) (j : ℕ) (hj : j < w.length) :
    ∃ t ∈ D.stations s w, t.2.2.length = j := by
  induction w generalizing s with
  | nil => simp at hj
  | cons b w ih =>
      by_cases h : j = w.length
      · exact ⟨(s, b, w), by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                              List.mem_cons_self, h.symm⟩
      · obtain ⟨t, ht, hl⟩ := ih (D.step s b) (by simp only [List.length_cons] at hj; omega)
        exact ⟨t, by rw [Tile.Construction.Passes.Driver.Driver.stations_cons]; exact
                        List.mem_cons_of_mem _ ht, hl⟩

end Stations

/-- Two equally long suffixes of the same list are equal. -/
theorem suffix_eq_of_length {l₁ l₂ l : List Bool} (h₁ : l₁ <:+ l) (h₂ : l₂ <:+ l)
    (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, hlen]

theorem qgeoClassB_all (s : QState) : ∀ b, qgeoClassB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qgeo_class (s : QState) (b : Bool) :
    qgeoOf s b < 7 ∧ (qgeoOf s b ≤ 3 → qcls s b = 0) ∧
      (qgeoOf s b = 4 → qcls s b = 2) ∧ (5 ≤ qgeoOf s b → qcls s b = 1) := by
  have h := qgeoClassB_all s b
  simp only [qgeoClassB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hg; rcases h2 with h2 | h2
    · exact absurd hg h2
    · exact h2
  · intro hg; rcases h3 with h3 | h3
    · exact absurd hg h3
    · exact h3
  · intro hg; rcases h4 with h4 | h4
    · exact absurd hg h4
    · exact h4

theorem qtailB_all (s : QState) : ∀ b, qtailB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem qtail_fact (s : QState) (b : Bool) (hp : qpost s = true) (hbad : s ≠ .q_BAD) :
    qcls s b = 1 ∧ (qdelta s b).1 = b ∧ qgeoOf s b = if b then 6 else 5 := by
  have h := qtailB_all s b
  simp only [qtailB, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hbad
  · exact ⟨h.1.1, h.1.2, h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- `qpost` persists along a row. -/
theorem qpost_stations (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hs : qpost s = true) (ht : t ∈ q6serDriver.stations s w) : qpost t.1 = true := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact ih (qdelta s b).2 ((order_parts s b).1 hs) ht

set_option backward.isDefEq.respectTransparency false in
/-- The final state of a row is the final state of the run from any station. -/
theorem qrun_station (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations s w) :
    (qrun s w).2 = (qrun t.1 (t.2.1 :: t.2.2)).2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons b w ih =>
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih (qdelta s b).2 ht

/-- `BAD` is absorbing. -/
theorem qrun_bad (w : List Bool) : (qrun .q_BAD w).2 = .q_BAD := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change (qrun (qdelta .q_BAD b).2 w).2 = _
      cases b <;> exact ih

/-- A row whose run ends in a `DONE` state never enters `BAD`. -/
theorem stations_not_bad (s : QState) (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (hdone : qdone (qrun s w).2 = true) (ht : t ∈ q6serDriver.stations s w) :
    t.1 ≠ QState.q_BAD := by
  intro hbad
  rw [qrun_station s w t ht, hbad, qrun_bad] at hdone
  exact absurd hdone (by decide)

section Delivered

variable (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The trigger suffix is a suffix of the delivered word. -/
theorem triggerSuffix_suffix :
    triggerSuffix ds <:+ deliveredWord d0 d1 mark c fs body ds := by
  refine ⟨wordPrefix d0 d1 mark c fs body ++ [false, false, false], ?_⟩
  rw [deliveredWord_split]
  simp [triggerSuffix, sepSym, List.append_assoc]

/-- **Station classification.** On the delivered grammar, the station with
the trigger suffix is the trigger; every earlier station is ordinary (class
0); every later station is a copying tail station in a non-`BAD` state. -/
theorem station_class (hfs : fs.length = 14) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    (t.2.2.length = (triggerSuffix ds).length → t = trig ds) ∧
    (t.2.2.length < (triggerSuffix ds).length →
      qpost t.1 = true ∧ t.1 ≠ QState.q_BAD) ∧
    ((triggerSuffix ds).length < t.2.2.length → qcls t.1 t.2.1 = 0) := by
  have htr := delivered_trigger_read d0 d1 mark c fs hfs body ds
  refine ⟨fun h => stations_unique q6serDriver _ _ t _ ht htr h, ?_, ?_⟩
  · intro hlt
    have hlater := stations_later q6serDriver _ _ _ t htr ht hlt
    have hpost : qpost (qdelta .q_BODY_15_0_p00 false).2 = true := by decide
    refine ⟨qpost_stations _ _ t hpost hlater, ?_⟩
    exact stations_not_bad _ _ t (deliveredWord_done d0 d1 mark c fs hfs body ds) ht
  · intro hlt
    by_contra hcls
    have hlater := stations_later q6serDriver _ _ t _ ht htr hlt
    have hp := qpost_stations _ _ _ ((order_parts t.1 t.2.1).2.1 hcls) hlater
    change qpost QState.q_BODY_15_0_p00 = true at hp
    exact absurd hp (by decide)

end Delivered

/-- Every Q6SER geometry carries the guide cell `(31,8,6)`: it is a cell of the guide link of
every station path. -/
theorem guide_checked (g : Fin 7) : pos 31 8 6 ∈ qgeom g :=
  Tile.Construction.Prefix.StationGeometryCells.qgeom_cases (fun L => pos 31 8 6 ∈ L) g
    (fun b w tail trigger _ => Tile.Construction.Prefix.StationGeometryCells.guide_cell_mem b w tail
        trigger)

theorem guide_mem (s : QState) (b : Bool) : pos 31 8 6 ∈ qgeom (qgeoOf s b) :=
  guide_checked ⟨_, (qgeo_class s b).1⟩

/-- Both tail geometries carry the Q6SEAL marker `(-3,18,-16)`: it is a cell of the marker link
of every tail station path. -/
theorem marker_checked : pos (-3) 18 (-16) ∈ qgeom 5 ∧ pos (-3) 18 (-16) ∈ qgeom 6 := by
  constructor
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rw [← e]
    exact Tile.Construction.Prefix.StationGeometryCells.marker_cell_mem _ _ _
  · have e := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
    simp only [↓reduceIte] at e
    rw [← e]
    exact Tile.Construction.Prefix.StationGeometryCells.marker_cell_mem _ _ _

/-- Every BACKWRITE material cell belongs to the trigger geometry: each is a cell of the
BACKWRITE source path, read at its index. -/
theorem triggerMaterial_checked :
    triggerMaterial.all (fun p => decide (p ∈ qgeom 4)) = true := by
  rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
  simp only [triggerMaterial, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  have h136 : Tile.Construction.Prefix.Backwrite.backwritePoints[136]? = some (-98, 18, -15) := by
      decide
  have h377 : Tile.Construction.Prefix.Backwrite.backwritePoints[377]? = some (-97, 25, -10) := by
      decide
  have h366 : Tile.Construction.Prefix.Backwrite.backwritePoints[366]? = some (-96, 20, -15) := by
      decide
  have h420 : Tile.Construction.Prefix.Backwrite.backwritePoints[420]? = some (-67, 18, -16) := by
      decide
  have h454 : Tile.Construction.Prefix.Backwrite.backwritePoints[454]? = some (-35, 18, -16) := by
      decide +kernel
  have h490 : Tile.Construction.Prefix.Backwrite.backwritePoints[490]? = some (-3, 18, -16) := by
      decide +kernel
  have h142 : Tile.Construction.Prefix.Backwrite.backwritePoints[142]? = some (-94, 17, -14) := by
      decide
  have h176 : Tile.Construction.Prefix.Backwrite.backwritePoints[176]? = some (-62, 19, -14) := by
      decide
  have h214 : Tile.Construction.Prefix.Backwrite.backwritePoints[214]? = some (-30, 19, -14) := by
      decide
  have h254 : Tile.Construction.Prefix.Backwrite.backwritePoints[254]? = some (2, 19, -14) := by
      decide
  exact ⟨Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h136,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h377,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h366,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h420,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h454,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h490,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h142,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h176,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h214,
    Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h254⟩

theorem trigger_geo : qgeoOf .q_BODY_15_0_p00 false = 4 := (rfl)

theorem trigger_mem {p : Position 3} (hp : p ∈ triggerMaterial) :
    p ∈ qgeom (qgeoOf .q_BODY_15_0_p00 false) := by
  rw [trigger_geo]
  simpa using List.all_eq_true.mp triggerMaterial_checked p hp

section Coverage

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- The probe row's input word is `1000` followed by the trigger suffix. -/
theorem probeWord_eq_trigger :
    true :: Tile.Construction.Probe.RowFrame.probeTail ds 0 =
      [true, false, false, false] ++ triggerSuffix ds := by
  simp [Tile.Construction.Probe.RowFrame.probeTail, probeWord, rowWord, triggerSuffix,
    Tile.Construction.Prefix.ReaderTriggerWord.probeTail, probeBits, sepSym,
        Tile.Construction.Probe.Word.endSym,
    Tile.Construction.Prefix.ReaderTriggerWord.endSym]

/-- The probe stations of row zero: bit, and suffix relation to the trigger. -/
theorem probe_station_bit
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (t : (Tile.Construction.Probe.Probe.probeDriver .even).State × Bool × List Bool)
    (ht : t ∈ (Tile.Construction.Probe.Probe.probeDriver .even).stations pInitial
      (true :: Tile.Construction.Probe.RowFrame.probeTail ds 0)) :
    t.2.2.length ≤ M + 1 ∧
    (t.2.2.length = M + 1 → t.2.1 = true) ∧
    (M - 2 ≤ t.2.2.length → t.2.2.length ≤ M → t.2.1 = false) ∧
    (t.2.2.length < M - 2 → (t.2.1 :: t.2.2) <:+ triggerSuffix ds) := by
  have hpw := probeWord_eq_trigger ds
  have hts : (triggerSuffix ds).length + 2 = M := triggerSuffix_length_add_two M ds hlen
  have hsuf := stations_suffix (Tile.Construction.Probe.Probe.probeDriver .even) _ _ t ht
  rw [hpw] at hsuf
  have hlt := (Tile.Construction.Probe.Probe.probeDriver .even).stations_length_lt _ _ t ht
  rw [hpw] at hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hlt
  have hd := List.suffix_iff_eq_drop.mp hsuf
  have hL : ([true, false, false, false] ++ triggerSuffix ds).length -
      (t.2.1 :: t.2.2).length = M + 1 - t.2.2.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hL] at hd
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro h
    have hi : M + 1 - t.2.2.length = 0 := by omega
    rw [hi] at hd
    simp only [List.drop_zero, List.cons_append, List.cons.injEq] at hd
    exact hd.1
  · intro h1 h2
    have hi : M + 1 - t.2.2.length = 1 ∨ M + 1 - t.2.2.length = 2 ∨
        M + 1 - t.2.2.length = 3 := by omega
    rcases hi with hi | hi | hi <;> rw [hi] at hd <;>
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append,
        List.cons.injEq] at hd <;> exact hd.1
  · intro h
    exact List.suffix_of_suffix_length_le hsuf (List.suffix_append _ _)
      (by simp only [List.length_cons]; omega)

/-- A geometry cell of a station, rewritten to any column/offset pair with the
same absolute x coordinate. -/
theorem hit_cp (w : List Bool) (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial w) (x y z : ℤ)
    (hp : pos x y z ∈ qgeom (qgeoOf t.1 t.2.1)) (a x' : ℤ)
    (h : 32 * ((C : ℤ) + 1 - t.2.2.length) + x = 32 * a + x') :
    ∃ pl ∈ qSchedule S C w, pl.position = cp a (x', y, z) := by
  obtain ⟨pl, hpl, hpos⟩ := qSchedule_hit S C w t ht _ hp
  refine ⟨pl, hpl, ?_⟩
  rw [hpos]
  exact cp_shift _ _ _ _ _ _ h

/-- A BACKWRITE material cell, rewritten to any column/offset pair. -/
theorem trig_cp (hfs : fs.length = 14) (x y z : ℤ) (hp : pos x y z ∈ triggerMaterial)
    (a x' : ℤ) (h : 32 * ((C : ℤ) + 1 - (triggerSuffix ds).length) + x = 32 * a + x') :
    ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds),
      pl.position = cp a (x', y, z) :=
  hit_cp S C _ (trig ds) (delivered_trigger_read d0 d1 mark c fs hfs body ds) x y z
    (trigger_mem hp) a x' h

/-- The row-zero read guard of a probe station, in the chain frame. -/
theorem read_pos (hlen : (probeWord (rowWord ds 0)).length = M + 2) (b : Bool) (j : ℕ) :
    Position.translate (rowOffset C M ds 0)
      (Position.translate ((Tile.Construction.Probe.Probe.probeDriver .even).origin j)
          (readGuard b)) =
      cp ((C : ℤ) + 1 - j) (2, if b then 17 else 19, -14) := by
  rw [rowOffset_of_coupling C M ds hlen 0]
  cases b <;> funext i <;> fin_cases i <;>
    simp [readGuard, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Probe.Probe.probeDriver, cp, cellPos, addCell, col, pos] <;> ring

/-- The first reset head guard, in the chain frame. -/
theorem headGuard_pos (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    resetHeadGuard C M ds 0 = cp ((C : ℤ) - M) (-1, 25, -10) := by
  unfold resetHeadGuard
  rw [rowOffset_of_coupling C M ds hlen 0, tail_length_of_coupling M ds hlen 0]
  funext i
  fin_cases i <;>
    simp [rowParity, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Probe.Probe.probeDriver, cp, cellPos, addCell, col, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- **Gate 2, occupancy.** For every delivered word, every initial occupied
requirement of CHAIN and the row-zero PROBE ledger is the inherited DRP stop or
a cell written by the actual Q6SER schedule. -/
theorem delivered_occ_covered (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ p ∈ initialOccNeed C M ds, p = drpStop ∨
      ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds), pl.position = p := by
  have hts : (triggerSuffix ds).length + 2 = M := triggerSuffix_length_add_two M ds hlen
  have htsw := (triggerSuffix_suffix d0 d1 mark c fs body ds).length_le
  rw [hC] at htsw
  have station_at : ∀ j : ℕ, j < C + 2 → ∃ t ∈ q6serDriver.stations qInitial
      (deliveredWord d0 d1 mark c fs body ds), t.2.2.length = j := by
    intro j hj
    exact stations_exists q6serDriver _ _ j (by rw [hC]; exact hj)
  intro p hp
  simp only [initialOccNeed, Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with (hb | hr) | hg
  · -- chain blockers
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    obtain ⟨k, a, hR, rfl⟩ := blockers_inv hu
    change cp a (bCell k) = drpStop ∨ ∃ pl ∈ qSchedule S C (deliveredWord d0 d1 mark c fs body ds),
      pl.position = cp a (bCell k)
    cases k <;> simp only [RB] at hR
    · -- qfork: the last station's fork
      obtain ⟨t, ht, hl⟩ := station_at 0 (by omega)
      have hfork : pos 31 1 0 ∈ qgeom (qgeoOf t.1 t.2.1) := by
        rw [← qgeom_eq, localMoves_fst]
        exact (Tile.Construction.Prefix.PrefixReader.stationSides_parts t.1 t.2.1).2.1
      right
      exact hit_cp S C _ t ht 31 1 0 hfork a (-1) (by rw [hl]; push_cast; omega)
    · -- guides
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = C + 2 - a := ⟨(C + 2 - a).toNat,
        Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨t, ht, hl⟩ := station_at j (by omega)
      right
      exact hit_cp S C _ t ht 31 8 6 (guide_mem _ _) a (-1) (by rw [hl]; omega)
    · -- the inherited DRP stop
      left
      rw [hR]
      simp [cp, cellPos, addCell, col, drpStop, bCell]
    · -- seal marks
      right
      by_cases hlo : a ≤ (C : ℤ) - M + 3
      · have hcase : a = (C : ℤ) - M + 1 ∨ a = (C : ℤ) - M + 2 ∨ a = (C : ℤ) - M + 3 := by
          omega
        rcases hcase with h | h | h
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-67) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-35) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
        · exact trig_cp S C d0 d1 mark c fs body ds hfs (-3) 18 (-16)
            (by simp [triggerMaterial]) a (-3) (by omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = C + 1 - a := ⟨(C + 1 - a).toNat,
          Int.toNat_of_nonneg (by omega)⟩
        obtain ⟨t, ht, hl⟩ := station_at j (by omega)
        obtain ⟨hp, hbad⟩ := (station_class d0 d1 mark c fs body ds hfs t ht).2.1
          (by rw [hl]; omega)
        have hg := (qtail_fact t.1 t.2.1 hp hbad).2.2
        have hmark : pos (-3) 18 (-16) ∈ qgeom (qgeoOf t.1 t.2.1) := by
          rw [hg]
          cases t.2.1
          · exact marker_checked.1
          · exact marker_checked.2
        exact hit_cp S C _ t ht (-3) 18 (-16) hmark a (-3) (by rw [hl]; omega)
    · -- seal west blocker
      right
      exact trig_cp S C d0 d1 mark c fs body ds hfs (-98) 18 (-15)
        (by simp [triggerMaterial]) a (-2) (by omega)
  · -- row-zero read guards
    right
    obtain ⟨t', ht', hq⟩ := mem_listUnion.mp hr
    rw [Finset.mem_singleton] at hq
    subst hq
    have ht0 : t' ∈ (Tile.Construction.Probe.Probe.probeDriver .even).stations pInitial
        (true :: Tile.Construction.Probe.RowFrame.probeTail ds 0) :=
      (mem_offset_stations_iff (Tile.Construction.Probe.Probe.probeDriver .even)
          (rowOffset C M ds 0)
        _ _ t').mp ht'
    rw [read_pos C M ds hlen]
    obtain ⟨hmax, hhead, hsep, htail⟩ := probe_station_bit M ds hlen t' ht0
    by_cases h1 : t'.2.2.length = M + 1
    · rw [hhead h1, h1]
      exact trig_cp S C d0 d1 mark c fs body ds hfs (-94) 17 (-14)
        (by simp [triggerMaterial]) _ 2 (by omega)
    by_cases h2 : M - 2 ≤ t'.2.2.length
    · rw [hsep h2 (by omega)]
      have hcase : t'.2.2.length = M ∨ t'.2.2.length = M - 1 ∨ t'.2.2.length = M - 2 := by
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcase with h | h | h <;> rw [h]
      · exact trig_cp S C d0 d1 mark c fs body ds hfs (-62) 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
      · exact trig_cp S C d0 d1 mark c fs body ds hfs (-30) 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
      · exact trig_cp S C d0 d1 mark c fs body ds hfs 2 19 (-14)
          (by simp [triggerMaterial]) _ 2 (by omega)
    · have hlt : t'.2.2.length < M - 2 := by omega
      obtain ⟨t, ht, hl⟩ := station_at t'.2.2.length (by omega)
      have hlt' : t.2.2.length < (triggerSuffix ds).length := by omega
      obtain ⟨hp, hbad⟩ := (station_class d0 d1 mark c fs body ds hfs t ht).2.1 hlt'
      obtain ⟨hcls, hcopy, -⟩ := qtail_fact t.1 t.2.1 hp hbad
      have hsq : (t.2.1 :: t.2.2) <:+ triggerSuffix ds :=
        List.suffix_of_suffix_length_le (stations_suffix q6serDriver _ _ t ht)
          (triggerSuffix_suffix d0 d1 mark c fs body ds)
          (by simp only [List.length_cons]; omega)
      have hbit : t.2.1 = t'.2.1 := by
        have := suffix_eq_of_length hsq (htail hlt) (by simp [hl])
        exact (List.cons.inj this).1
      have hstore' : pos 2 (if t.2.1 then 17 else 19) (-14) ∈ qgeom (qgeoOf t.1 t.2.1) := by
        have h := ((q6ser_writes t.1 t.2.1).2.2 hcls).1
        rw [qgeom_eq, hcopy] at h
        generalize t.2.1 = b at h ⊢
        cases b <;> simpa [probeStore] using h
      rw [← hbit]
      exact hit_cp S C _ t ht 2 _ (-14) hstore' _ 2 (by rw [hl])
  · -- the first reset head guard
    right
    rw [hg, headGuard_pos C M ds hlen]
    exact trig_cp S C d0 d1 mark c fs body ds hfs (-97) 25 (-10)
      (by simp [triggerMaterial]) _ (-1) (by omega)

end Coverage

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.EntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Probe.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A cell of the numeric CHAIN walk is the site of an actual CHAIN role. -/
theorem chain_role_of_walk (ctx : ReceiverContext code) (point : Position 3)
    (h : point ∈ (Tile.Construction.Chain.Chain.walkMoves ctx.C ctx.M).map Prod.fst) :
    ∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.walkMovesS_pos ctx.side] at h
  obtain ⟨mv, hmv, hpos⟩ := List.mem_map.mp h
  have hm : (ctx.place mv.1, mv.2) ∈ ctx.chainMoves := by
    unfold ReceiverContext.chainMoves
    exact List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- An input read guard of row zero is not the inherited DRP stop (heights `17, 19` vs `8`). -/
theorem readCell_ne_drp (C M : ℕ) (ds : List Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Probe.LedgerChainSeparation.initialReadCells C M ds) :
    q ≠ Tile.Construction.Prefix.ReaderChainMaterial.drpStop := by
  obtain ⟨t, -, hq⟩ := Tile.Construction.Passes.Declared.mem_listUnion.mp hq
  rw [Finset.mem_singleton] at hq
  subst hq
  intro h
  have h1 := congrFun h 1
  cases hb : t.2.1 <;>
    simp [hb, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Probe.Probe.probeDriver, Tile.Construction.Probe.RowFrame.rowOffset,
          Tile.Construction.Prefix.Q6serGen.readGuard,
      Tile.Construction.Prefix.ReaderChainMaterial.drpStop,
          Tile.Checker.TreeStock.pos] at h1 <;> omega

include hcode hseed in
/-- Every occupied need of PROBE row `0` is a cell of an actual Q6 role or CHAIN role. -/
theorem probe_zero_point_proof (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (hrow : row.val = 0) (point : Position 3)
    (hp : point ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
        ctx.fields.ds row.val).cutOccupied
      Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)) :
    (∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = ctx.place point) ∨
    (∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point) := by
  rw [hrow] at hp
  have hq : point ∈ (Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
      0).cutOccupied
      Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
          ctx.fields.ds 0) := by
    exact Eq.mp (congrArg (fun X => point ∈ X)
      ((Tile.Construction.Probe.TailSim.rowSim ctx.side ctx.C ctx.M ctx.fields.ds 0).cutOccupied_eq
        Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
            ctx.fields.ds 0))) hp
  rcases Tile.Construction.Probe.LedgerChainSeparation.first_occupied_initial_or_written ctx.C ctx.M
      ctx.fields.ds
      ctx.fields.probe_length point hq with hr | hw
  · left
    have hinit : point ∈ Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial.initialOccNeed
        ctx.C ctx.M ctx.fields.ds :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    rcases Tile.Construction.Prefix.ReaderChainMaterial.delivered_occ_covered
        Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.M
        ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0
        ctx.fields.fields ctx.fields.body ctx.fields.ds ctx.fields.fields_length
        ctx.fields.full_length ctx.fields.probe_length point hinit with hd | ⟨pl, hpl, hpos⟩
    · exact (readCell_ne_drp _ _ _ _ hr hd).elim
    · exact q6_role_of_delivered (hcode := hcode) (hseed := hseed) ctx point pl hpl hpos
  · right
    simp only [Tile.Construction.Chain.ProbeCut.chainEffect, List.mem_toFinset] at hw
    exact chain_role_of_walk ctx point hw

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Probe.EntryCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.EntryCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (hrow : row.val = 0) (point : Position 3)
    (hp : point ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
        ctx.fields.ds row.val).cutOccupied
      Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)),
    (∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = ctx.place point) ∨
    (∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point) :=
  @Tile.Construction.Probe.EntryCover.probe_zero_point_proof
end
