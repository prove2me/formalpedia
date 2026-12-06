-- Prove2me | solution 1 for Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:00:00.692545+00:00
-- url     : https://prove2.me/submissions/eec603f9-ffc9-4b7c-8a0b-6c693247b9d4

import Definitions.hex_a9.hex_cb.Def_Tile_Construction_Probe_ResetClassBoxes
import Definitions.hex_1f.hex_1a.Def_Tile_Construction_Passes_SepFilter
import Definitions.hex_99.hex_0b.Def_Tile_Construction_Prefix_ReaderChainVacancy
import Theorems.hex_ff.hex_a4.Thm_Tile_Construction_Prefix_ReaderChainVacancy_q_chain_checked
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
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Init.Data.Fin.Basic
import Init.Data.List.OfFn
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.Perm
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
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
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
import Mathlib.Logic.Function.Basic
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
import Init.Data.Nat.Lemmas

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

-- source: Tile.Geometry.SegmentBoxes
section

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- `inBoxB` as six inequalities (proved on variables; callers state the components of a
concrete box or cell by `show`, so no tuple projection is left to `simp`). -/
theorem inBoxB_iff (b : Box) (c : Pt3) :
    inBoxB b c = true ↔
      ((((b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1) ∧ b.1.2.1 ≤ c.2.1) ∧ c.2.1 ≤ b.2.2.1) ∧
        b.1.2.2 ≤ c.2.2) ∧ c.2.2 ≤ b.2.2.2 := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq, iff_self]

theorem Cover.sub {L M : List Pt3} {S : List Box} (h : Cover M S) (hLM : ∀ c ∈ L, c ∈ M) :
    Cover L S := fun c hc => h c (hLM c hc)

theorem Cover.append {L M : List Pt3} {S T : List Box} (hL : Cover L S) (hM : Cover M T) :
    Cover (L ++ M) (S ++ T) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨b, hb, hcb⟩ := hL c hc
    exact ⟨b, List.mem_append.mpr (Or.inl hb), hcb⟩
  · obtain ⟨b, hb, hcb⟩ := hM c hc
    exact ⟨b, List.mem_append.mpr (Or.inr hb), hcb⟩

/-- **A shifted list is covered by the shifted boxes.** -/
theorem Cover.map_shift {L : List Pt3} {S : List Box} (h : Cover L S) (v : Pt3) :
    Cover (L.map fun c => shift c v) (S.map fun s => shiftBox s v) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hin⟩ := h c0 hc0
  refine ⟨shiftBox s v, List.mem_map.mpr ⟨s, hs, rfl⟩, (inBoxB_iff _ _).2 ?_⟩
  have h := (inBoxB_iff s c0).1 hin
  show ((((s.1.1 + v.1 ≤ c0.1 + v.1 ∧ c0.1 + v.1 ≤ s.2.1 + v.1) ∧
      s.1.2.1 + v.2.1 ≤ c0.2.1 + v.2.1) ∧ c0.2.1 + v.2.1 ≤ s.2.2.1 + v.2.1) ∧
      s.1.2.2 + v.2.2 ≤ c0.2.2 + v.2.2) ∧ c0.2.2 + v.2.2 ≤ s.2.2.2 + v.2.2
  omega

export Tile.Geometry.Segments (axisSegment polyline)

theorem inBoxB_segBox {a b c : Pt3}
    (hx : (a.1 ≤ c.1 ∧ c.1 ≤ b.1) ∨ (b.1 ≤ c.1 ∧ c.1 ≤ a.1))
    (hy : (a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ c.2.1 ∧ c.2.1 ≤ a.2.1))
    (hz : (a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ a.2.2)) :
    inBoxB (segBox a b) c = true := by
  have h1 := Int.min_le_left a.1 b.1
  have h2 := Int.min_le_right a.1 b.1
  have h3 := Int.le_max_left a.1 b.1
  have h4 := Int.le_max_right a.1 b.1
  have h5 := Int.min_le_left a.2.1 b.2.1
  have h6 := Int.min_le_right a.2.1 b.2.1
  have h7 := Int.le_max_left a.2.1 b.2.1
  have h8 := Int.le_max_right a.2.1 b.2.1
  have h9 := Int.min_le_left a.2.2 b.2.2
  have h10 := Int.min_le_right a.2.2 b.2.2
  have h11 := Int.le_max_left a.2.2 b.2.2
  have h12 := Int.le_max_right a.2.2 b.2.2
  refine (inBoxB_iff _ _).2 ?_
  show ((((min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∧ min a.2.1 b.2.1 ≤ c.2.1) ∧
      c.2.1 ≤ max a.2.1 b.2.1) ∧ min a.2.2 b.2.2 ≤ c.2.2) ∧ c.2.2 ≤ max a.2.2 b.2.2
  omega

/-- An end coordinate lies between the ends. -/
theorem between_left (u v : Int) : (u ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ u) := by omega

theorem segBox_left (a b : Pt3) : inBoxB (segBox a b) a = true :=
  inBoxB_segBox (between_left _ _) (between_left _ _) (between_left _ _)

/-- A unit step `i + 1 ≤ |b - a|` from `a` towards `b` stays between `a` and `b`. -/
theorem step_between (a b : Int) (i : Nat) (hi : i < (b - a).natAbs) :
    (a ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ b) ∨
      (b ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ a) := by
  have hi' : (i : Int) < ((b - a).natAbs : Int) := by omega
  by_cases hp : 0 < b - a
  · rw [if_pos hp]
    have hn : (((b - a).natAbs : Nat) : Int) = b - a := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  · rw [if_neg hp]
    have hn : (((b - a).natAbs : Nat) : Int) = a - b := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    omega

/-- **An axis segment lies in the box of its ends.** -/
theorem axisSegment_inBox {a b q : Pt3} (hq : q ∈ axisSegment a b) :
    inBoxB (segBox a b) q = true := by
  simp only [axisSegment] at hq
  split at hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact inBoxB_segBox (step_between _ _ i (List.mem_range.mp hi)) (between_left _ _)
      (between_left _ _)
  · split at hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (step_between _ _ i (List.mem_range.mp hi))
        (between_left _ _)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (between_left _ _)
        (step_between _ _ i (List.mem_range.mp hi))

/-- **A polyline lies in the boxes of its corner segments.** -/
theorem cover_polyline : ∀ xs : List Pt3, Cover (polyline xs) (cornerBoxes xs)
  | [] => fun c hc => by simp [polyline] at hc
  | [a] => fun c hc => by
    simp only [Tile.Geometry.Segments.polyline, Tile.Geometry.Segments.polyFrom,
      List.mem_singleton] at hc
    refine ⟨segBox a a, by simp [cornerBoxes], ?_⟩
    rw [hc]
    exact segBox_left a a
  | a :: b :: rest => fun c hc => by
    -- `a :: axisSegment a b ++ L` is `(a :: axisSegment a b) ++ L`
    rw [Tile.Geometry.Segments.polyline_cons_cons] at hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · refine ⟨segBox a b, by simp [cornerBoxes], ?_⟩
      rw [hc]
      exact segBox_left a b
    · exact ⟨segBox a b, by simp [cornerBoxes], axisSegment_inBox hc⟩
    · obtain ⟨s, hs, hcs⟩ := cover_polyline (b :: rest) c (List.mem_of_mem_drop hc)
      exact ⟨s, by simp only [cornerBoxes, List.mem_cons]; exact Or.inr hs, hcs⟩

end Tile.Checker.SegmentBoxes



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

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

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

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- The bounds of every source segment. -/
theorem segBounds_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 25 ∧
      -98 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ∧
      ∀ c ∈ offCells, boxOff (Tile.Geometry.Segments.firstStep ab.1 ab.2) ab.2 c = true := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
theorem backwrite_source_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- Every BACKWRITE cell lies at x at most 8, by its seventy-eight source corners. -/
theorem backwrite_x_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.1 ≤ 8 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.1 (hb ab hab)

/-- Every BACKWRITE cell lies at height at most 25, by its seventy-eight source corners. -/
theorem backwrite_y_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.1 ≤ 25 := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.2.2.1 (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.1

/-- Every BACKWRITE cell lies at x at least -98, by its seventy-eight source corners. -/
theorem backwrite_x_ge (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    -98 ≤ q.1 := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.2.1 hr.1

/-- No BACKWRITE cell is one of `Tile.Construction.Prefix.Backwrite.offCells`. -/
theorem backwrite_off (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints)
    (c : Pt) (hc : c ∈ Tile.Construction.Prefix.Backwrite.offCells) : q ≠ c := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hoff := (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.2.2 c hc
  rintro rfl
  simp only [Tile.Construction.Prefix.Backwrite.boxOff, Bool.not_eq_true', decide_eq_false_iff_not]
      at hoff
  exact hoff hr

end Tile.Construction.Prefix.PathGeometry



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

/-- A Boolean property of every cell of a station path, link by link. -/
theorem positions_all (P : Position 3 → Bool) (b w tail trigger : Bool)
    (hr : (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
      (readerPos b)).all P = true)
    (hs : (store b w).all P = true)
    (hd : tail = true → (double w).all P = true)
    (hret : (returning w).all P = true)
    (hlo : P (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)) = true)
    (hm : tail = true → marker.all P = true)
    (hbw : trigger = true → backwrite.all P = true)
    (hg : guide.all P = true)
    (hf : P (pos 31 1 0) = true) :
    (positions b w tail trigger).all P = true := by
  unfold positions
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, ?_⟩, hret⟩, hlo⟩, ?_⟩, ?_⟩, hg⟩, hf⟩
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hd (Eq.refl true)
  · cases tail
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hm (Eq.refl true)
  · cases trigger
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil]
    · simpa only [↓reduceIte] using hbw (Eq.refl true)

/-- The BACKWRITE link is its source path, read in order. -/
theorem backwrite_eq_map :
    backwrite = Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q =>
        pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [backwrite, Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [backwrite, Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- Every BACKWRITE cell is a cell of its source path. -/
theorem mem_backwrite {q : Position 3} (hq : q ∈ backwrite) :
    ∃ p ∈ Tile.Construction.Prefix.Backwrite.backwritePoints, q = pos p.1 p.2.1 p.2.2 := by
  rw [backwrite_eq_map] at hq
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hq
  exact ⟨p, hp, he.symm⟩

end Tile.Construction.Prefix.StationGeometryCells



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Chain.SepXBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover colClashB sepAllB cornerBoxes cover_polyline segBox segBox_left)

/-- One cell, covered by its point box. -/
theorem cover_single (c : Cell) : Cover [c] [segBox c c] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨segBox c c, List.mem_singleton.mpr rfl, segBox_left c c⟩

/-- The Q6SER `axisSegment` is the library one (same body). -/
theorem q6_axisSegment_eq (a b : Cell) :
    Tile.Construction.Prefix.Guide.axisSegment a b = Tile.Checker.SegmentBoxes.axisSegment a b :=
        rfl

/-- The Q6SER `polyline` is the library one. -/
theorem q6_polyline_eq : ∀ xs : List Cell,
    Tile.Construction.Prefix.Guide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Prefix.Guide.polyline]
    rw [q6_axisSegment_eq, q6_polyline_eq (b :: rest)]

/-- **A Q6SER polyline lies in the boxes of its corner segments.** -/
theorem cover_q6polyline (xs : List Cell) :
    Cover (Tile.Construction.Prefix.Guide.polyline xs) (cornerBoxes xs) := by
  rw [q6_polyline_eq]
  exact cover_polyline xs

/-- A polyline whose first step is a single cell, without its first corner, is the
polyline from its second corner. -/
theorem polyline_drop_unit {a b : Cell} {r : List Cell}
    (h : Tile.Construction.Prefix.Guide.axisSegment a b = [b]) :
    (Tile.Construction.Prefix.Guide.polyline (a :: b :: r)).drop 1 =
        Tile.Construction.Prefix.Guide.polyline (b :: r) := by
  show Tile.Construction.Prefix.Guide.axisSegment a b ++
      (Tile.Construction.Prefix.Guide.polyline (b :: r)).drop 1 = _
  rw [h]
  cases r <;> rfl

theorem mem_foldl_addNewBox : ∀ (L acc : List Box) (B : Box), B ∈ acc ∨ B ∈ L →
    B ∈ L.foldl addNewBox acc
  | [], acc, B, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | C :: L, acc, B, h => by
    rw [List.foldl_cons]
    apply mem_foldl_addNewBox L
    rcases h with h | h
    · left
      unfold addNewBox
      split
      · exact h
      · exact List.mem_cons.mpr (Or.inr h)
    · rcases List.mem_cons.mp h with h | h
      · left
        rw [← h]
        unfold addNewBox
        split
        · assumption
        · exact List.mem_cons.mpr (Or.inl rfl)
      · exact Or.inr h

theorem mem_boxUnion {L : List Box} {B : Box} (h : B ∈ L) : B ∈ boxUnion L :=
  mem_foldl_addNewBox L [] B (Or.inr h)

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

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem route_append : ∀ a b : List (CKind × ℤ), route (a ++ b) = route a ++ route b
  | [], _ => rfl
  | x :: a, b => by
      show pm x ++ route (a ++ b) = (pm x ++ route a) ++ route b
      rw [route_append a b, List.append_assoc]

theorem route_full (n m : ℕ) : route (full n m) = walkMoves n m ++ [exitMove n m] := by
  have e : full n m = ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
      (mtail n ++ (qtail 2 n ++ wtail n m))) ++ [(.X, (n : ℤ) - m)] := by
    simp [full, List.append_assoc]
  rw [e, route_append]
  rfl

theorem mem_mtail : ∀ (i : ℕ) (x : CKind × ℤ), x ∈ mtail i →
    (x.1 = .M ∧ 0 ≤ x.2 ∧ x.2 ≤ i) ∨ x = (.HE, 1)
  | 0, x, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr rfl
  | i + 1, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_mtail i x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, h2, by omega⟩
        · exact Or.inr h

theorem mem_qtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ qtail c k →
    (x.1 = .Q ∧ c ≤ x.2 ∧ x.2 ≤ c + k) ∨ x = (.TC, c + k - 1)
  | 0, c, x, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩
      · rcases mem_qtail k (c + 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem mem_wtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ wtail c k →
    (x.1 = .W ∧ c - k ≤ x.2 ∧ x.2 ≤ c) ∨ x = (.HS, c - k)
  | 0, c, x, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, by simp, le_rfl⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_wtail k (c - 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem mem_full {n m : ℕ} {x : CKind × ℤ} (h : x ∈ full n m) : R n m x.1 x.2 := by
  simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | h | h | h | rfl
  · exact rfl
  · exact rfl
  · rcases mem_mtail n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · rcases mem_qtail n 2 x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 (by omega)
    · show (2 : ℤ) + n - 1 = n + 1
      ring
  · rcases mem_wtail m n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · exact rfl

theorem sepX_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepX bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    cp a p ≠ cp b q := by
  intro heq
  have heq' := cellPos_injective heq
  simp only [addCell, col, Prod.mk.injEq] at heq'
  obtain ⟨hx, hy, hz⟩ := heq'
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Passes.SepFilter
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

theorem testBit_foldl_of_testBit (k : ℕ) : ∀ (L : List Cell) (m : ℕ), m.testBit k = true →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit k = true
  | [], _, h => h
  | _ :: L, _, h => testBit_foldl_of_testBit k L _ (by rw [Nat.testBit_or, h, Bool.true_or])

theorem testBit_foldl_of_mem : ∀ (L : List Cell) (m : ℕ) {c : Cell}, c ∈ L →
    (L.foldl (fun m c => m ||| 2 ^ clashKey c) m).testBit (clashKey c) = true
  | _ :: L, _, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact testBit_foldl_of_testBit _ L _
          (by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])
      · exact testBit_foldl_of_mem L _ h

theorem testBit_clashMask {L : List Cell} {c : Cell} (h : c ∈ L) :
    (clashMask L).testBit (clashKey c) = true :=
  testBit_foldl_of_mem L 0 h

/-- Cells that clash have the same key. -/
theorem clashKey_eq {p q : Cell} (hy : p.2.1 = q.2.1) (hz : p.2.2 = q.2.2)
    (hx : (p.1 - q.1) % 32 = 0) : clashKey p = clashKey q := by
  have h : p.1 % 32 = q.1 % 32 := by omega
  simp only [clashKey, h, hy, hz]

/-- **`sepX` reduced to the cells that can clash.** -/
theorem sepX_of_filter {bad : ℤ → Bool} {L1 L2 : List Cell}
    (h : sepX bad (L1.filter fun p => (clashMask L2).testBit (clashKey p))
      (L2.filter fun q => (clashMask L1).testBit (clashKey q)) = true) :
    sepX bad L1 L2 = true := by
  unfold sepX at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  rw [List.all_eq_true]
  intro q hq
  by_cases hc : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hy, hz⟩, hx⟩, -⟩ := hc
    have hk := clashKey_eq hy hz hx
    have hp' : p ∈ L1.filter fun p => (clashMask L2).testBit (clashKey p) :=
      List.mem_filter.mpr ⟨hp, by rw [hk]; exact testBit_clashMask hq⟩
    have hq' : q ∈ L2.filter fun q => (clashMask L1).testBit (clashKey q) :=
      List.mem_filter.mpr ⟨hq, by rw [← hk]; exact testBit_clashMask hp⟩
    exact List.all_eq_true.mp (h p hp') q hq'
  · simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr hc

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Probe.ResetBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox segBox_left inBoxB_iff)

theorem tail_points_eq :
    Tile.Construction.Prefix.Stitch.points .tail =
      (Tile.Construction.Prefix.Guide.polyline
          Tile.Construction.Prefix.Stitch.tailCorners).dropLast := rfl

theorem lowerFirst_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerFirst =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerFirstCorners :=
          rfl

theorem lowerMiddle_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerMiddle =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerMiddleCorners :=
          rfl

theorem head_points_eq :
    Tile.Construction.Prefix.ProbeResetLN.points .head =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.headCorners := rfl

theorem entry_cell_map (L : List Entry) : L.map Entry.cell = L.map resetEntryPt := rfl

theorem map_resetShift (d : ℤ) (L : List Cell) :
    L.map (resetShift d) = L.map fun c => shift c (d, 0, 0) :=
  List.map_congr_left fun c _ => by
    show (c.1 + d, c.2.1, c.2.2) = (c.1 + d, c.2.1 + 0, c.2.2 + 0)
    rw [Int.add_zero, Int.add_zero]

theorem tail_covers (p : Parity) : Cover ((resetTail p).map Entry.cell) tailBoxes := by
  rw [entry_cell_map, resetTail_points, tail_points_eq, map_resetShift]
  unfold tailBoxes
  refine Tile.Checker.SegmentBoxes.Cover.append
    (Tile.Checker.SegmentBoxes.Cover.map_shift ?_ _) (cover_single _)
  exact (cover_q6polyline Tile.Construction.Prefix.Stitch.tailCorners).sub
    fun c hc => List.mem_of_mem_dropLast hc

theorem lower_covers (p : Parity) (s : Bool) :
    Cover ((if s then resetLowerFirst p else resetLowerMid p).map Entry.cell) (lowerBoxes s) := by
  cases s
  · show Cover ((resetLowerMid p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerMiddleCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerMid_points, lowerMiddle_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _
  · show Cover ((resetLowerFirst p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerFirstCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerFirst_points, lowerFirst_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _

theorem west_covers (p : Parity) : Cover ((resetWest p).map Entry.cell) [westBox] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
  refine ⟨westBox, List.mem_singleton.mpr rfl, (inBoxB_iff _ _).2 ?_⟩
  show ((((0 ≤ e.1 ∧ e.1 ≤ 29) ∧ 8 ≤ e.2.1) ∧ e.2.1 ≤ 8) ∧ 5 ≤ e.2.2.1) ∧ e.2.2.1 ≤ 5
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem mfork_covers (p : Parity) :
    Cover ((resetMfork p).map Entry.cell) [segBox (-1, 8, 5) (-1, 8, 5)] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
  have hcell : Entry.cell e = (-1, 8, 5) := by
    show (e.1, e.2.1, e.2.2.1) = (-1, 8, 5)
    rw [h1, h2, h3]
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rw [hcell]
  exact segBox_left _ _

theorem head_covers (p : Parity) : Cover ((resetHead p).map Entry.cell) headBoxes := by
  rw [entry_cell_map, resetHead_points, head_points_eq, map_resetShift]
  exact (cover_q6polyline _).map_shift _

end Tile.Construction.Probe.ResetBoxes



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

-- source: Tile.Construction.Probe.ResetData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

open Tile.Construction.Probe.ResetBoxes

open Tile.Checker.SegmentBoxes (Cover segBox)

theorem col_covers (p : Parity) (s : Bool) : Cover ((colT p s).map Entry.cell) (colBoxes s) := by
  unfold colT colBoxes
  rw [List.map_append, List.map_append]
  exact ((lower_covers p s).append (west_covers p)).append (mfork_covers p)

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- Every placement of the column pass is a column entry at its column. -/
theorem col_placement (S : System 3 Label) (p : Parity) (n : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    ∃ k : ℕ, ∃ e, ((k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) ∧
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((resetDriver p n).mem_passSchedule S true _ pl).mp hpl
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq0
  refine ⟨t.2.2.length, e, ?_, ?_⟩
  · have he' : e ∈ colT p t.1 := he
    rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at he'; exact Or.inl ⟨h2, he'⟩
    · rw [h1] at he'; exact Or.inr ⟨h2, he'⟩
  · exact station_pos p n _ _

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

theorem head_placement (S : System 3 Label) (p : Parity) (n : ℕ) (pl : S.Placement)
    (hpl : pl ∈ (headMoves p n).map (Move.toPlacement S)) :
    ∃ e ∈ resetHead p, pl.position = cp (-(n : ℤ)) (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, rfl⟩

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.GuideProducer (guideCell pgeoOf_lt)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox segBox_left inBoxB_iff)

open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)

open Tile.Construction.Probe.ResetBoxes

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

theorem posCell_probePosition (r : Cell) : posCell (probePosition r) = r := by
  rcases r with ⟨x, y, z⟩
  rfl

/-- The station path of flags `p b w` is the polyline of its corners after the incoming
parent: the parent's first step is the single cell `(-1, 1, 1)`. -/
theorem pgeom_shape_polyline (p b w : Bool) :
    pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
      (Tile.Construction.Prefix.Guide.polyline (probeCorners p b w).tail).map probePosition := by
  rw [pgeom_shape_segments]
  congr 1
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  have hc : probeCorners p b w = (-1, 1, 0) :: (-1, 1, 1) :: (probeCorners p b w).drop 2 := by
    cases p <;> cases b <;> cases w <;> rfl
  rw [hc, List.tail_cons]
  refine polyline_drop_unit ?_
  rfl

theorem shape_covers (p b w : Bool) :
    Cover (pgCells (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w))
        (shapeBoxes p b w) := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  rw [pgeom_shape_polyline] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rw [posCell_probePosition]
  exact cover_q6polyline _ r hr

theorem shapeBoxes_sub (p b w : Bool) : ∀ B ∈ shapeBoxes p b w, B ∈ probeBoxes := by
  intro B hB
  have hb : ∀ x : Bool, x ∈ [false, true] := fun x => by cases x <;> simp
  exact mem_boxUnion (List.mem_flatMap.mpr ⟨p, hb p, List.mem_flatMap.mpr
    ⟨b, hb b, List.mem_flatMap.mpr ⟨w, hb w, hB⟩⟩⟩)

theorem pgCells_covers (g : ℕ) : Cover (pgCells g) probeBoxes := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  obtain ⟨B, hB, h⟩ := shape_covers p b w (posCell q) (List.mem_map_of_mem hq)
  exact ⟨B, shapeBoxes_sub p b w B hB, h⟩

end Tile.Construction.Probe.RowReset



end

-- source: Tile.Construction.Probe.RowChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowReset

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- The local move positions are exactly the indexed probe geometry; this connects station writes to finite separation certificates. -/
theorem geom_eq (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
  have hlen := plen_ok p s b
  rw [localMoves_fst]
  unfold ptemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

end Tile.Construction.Probe.RowChain



end

-- source: Tile.Construction.Probe.ResetClassBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetClassBoxes

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.RowReset (probeBoxes)

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift segBox inBoxB inBoxB_iff)

/-- A cell of a box in the height band is in the band. -/
theorem y_of_yBox {b : Box} {c : Cell} (hb : yBox b = true) (hc : inBoxB b c = true) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  simp only [yBox, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, _⟩, _⟩ := (inBoxB_iff b c).1 hc
  exact ⟨le_trans hb.1 h3, le_trans h4 hb.2⟩

/-- Every cell of a list covered by boxes in the height band is in the band. -/
theorem all_y_of_cover {L : List Cell} {S : List Box} (h : Cover L S)
    (hS : S.all yBox = true) :
    L.all (fun c => decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true] at hS ⊢
  intro c hc
  obtain ⟨b, hb, hin⟩ := h c hc
  exact decide_eq_true (y_of_yBox (hS b hb) hin)

/-- The station boxes lie in the height band. -/
theorem probeBoxes_y : probeBoxes.all yBox = true := by
  decide +kernel

/-- The reset class boxes lie in the height band. -/
theorem classBoxes_y : ∀ k : Fin 5, (classBoxes k).all yBox = true := by
  decide +kernel

end Tile.Construction.Probe.ResetClassBoxes



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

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

-- source: Tile.Construction.Prefix.ReaderProbeLedgerSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Prefix.Q6serGen

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset (pgCells pgCells_covers)

open Tile.Construction.Probe.ResetBoxes (tail_covers head_covers)

open Tile.Checker.SegmentBoxes (Cover)

/-- Each reset class is covered by the corner boxes of its source path
(`Tile.Construction.Probe.ResetClassBoxes.classBoxes`). -/
theorem resetClass_covers (p : Parity) (k : Fin 5) :
    Cover (resetClassCells p k) (Tile.Construction.Probe.ResetClassBoxes.classBoxes k) := by
  fin_cases k
  · exact tail_covers p
  · exact col_covers p true
  · exact col_covers p false
  · exact head_covers p
  · exact cover_single ((-1, 18, 1) : Cell)

/-- All eight probe geometries have the uniform y bounds: their boxes do
(`Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y`). -/
theorem probe_y_checked (g : Fin 8) : (pgCells g).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (pgCells_covers g) Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y

/-- The reset pieces and their handoff have the same uniform y bounds: their
boxes do (`Tile.Construction.Probe.ResetClassBoxes.classBoxes_y`). -/
theorem reset_y_checked (p : Parity) (k : Fin 5) :
    (resetClassCells p k).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (resetClass_covers p k)
    (Tile.Construction.Probe.ResetClassBoxes.classBoxes_y k)

/-- Read back the kernel certificate as inequalities for a probe cell. -/
theorem probe_y_bounds (g : Fin 8) (c : Cell) (hc : c ∈ pgCells g) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (probe_y_checked g) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

/-- Read back the kernel certificate as inequalities for a reset need cell. -/
theorem reset_y_bounds (p : Parity) (k : Fin 5) (c : Cell)
    (hc : c ∈ resetClassCells p k) : (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (reset_y_checked p k) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

end Tile.Construction.Prefix.ReaderProbeLedgerSeparation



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

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes tail_covers colBoxes headBoxes head_covers)

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

/-- Convert the absolute row frame and a local column into certificate form. -/
theorem row_translate_cp (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (k : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds k) (cp a c) =
      cp ((n : ℤ) + 1 + a) (frameCell k c) := by
  rw [rowOffset_of_coupling n m ds hlen k]
  funext i
  fin_cases i <;> simp [Position.translate_apply, cp, cellPos, col, addCell, frameCell,
                      pos] <;> ring

/-- The final exit is in the row's rightmost column, regardless of state. -/
theorem row_final_position (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (w : List Bool) :
    ((rowDriver n m ds k).finalExit s b w).1 =
      Position.translate (rowOffset n m ds k) (pos 31 2 0) := by
  rfl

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

open Tile.Construction.Prefix.PrefixReader (q6serDriver localMoves localMoves_fst order_parts)

open Tile.Construction.Chain.Chain

open Tile.Construction.Prefix.ReaderWord (qrun bitSym sepSym)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderTriggerRead (delivered_trigger_read)

open Tile.Construction.Prefix.ReaderBackwriteProducer (backwriteCell)

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Probe.RowTransport (shiftPlacement offset_passSchedule mem_offset_stations_iff)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity rowOffset_of_coupling tail_length_of_coupling rowDriver_origin)

open Tile.Construction.Probe.Word (probeWord rowWord)

open Tile.Construction.Probe.RowReset (posCell pgCells cellPos_posCell)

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
/-- Every Q6SER placement is a geometry cell of one of its stations, at the
station's column. -/
theorem qSchedule_geometry {S : System 3 Label} {C : ℕ} {w : List Bool}
    {pl : S.Placement} (h : pl ∈ qSchedule S C w) :
    ∃ t ∈ q6serDriver.stations qInitial w, ∃ c ∈ qgCells (qgeoOf t.1 t.2.1),
      pl.position = cp ((C : ℤ) + 1 - t.2.2.length) c := by
  unfold qSchedule qDriver at h
  rw [offset_passSchedule] at h
  obtain ⟨pl0, h0, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, ht, q, hq, rfl⟩ := (q6serDriver.mem_passSchedule S qInitial w pl0).mp h0
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ qgeom (qgeoOf t.1 t.2.1) := by
      rw [← qgeom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate (qFrame C)
      (Position.translate (q6serDriver.origin t.2.2.length) q.1) = _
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

/-- Geometry locates the station relative to the trigger. -/
theorem station_geometry_region (hfs : fs.length = 14)
    (t : q6serDriver.State × Bool × List Bool)
    (ht : t ∈ q6serDriver.stations qInitial (deliveredWord d0 d1 mark c fs body ds)) :
    qgeoOf t.1 t.2.1 < 7 ∧
    (qgeoOf t.1 t.2.1 ≤ 3 → (triggerSuffix ds).length < t.2.2.length) ∧
    (qgeoOf t.1 t.2.1 = 4 → t.2.2.length = (triggerSuffix ds).length) ∧
    (5 ≤ qgeoOf t.1 t.2.1 → t.2.2.length < (triggerSuffix ds).length ∧
      (t.2.1 = true ↔ qgeoOf t.1 t.2.1 = 6) ∧ (t.2.1 :: t.2.2) <:+ triggerSuffix ds) := by
  obtain ⟨hlt7, h03, h4, h56⟩ := qgeo_class t.1 t.2.1
  obtain ⟨hEq, hLt, hGt⟩ := station_class d0 d1 mark c fs body ds hfs t ht
  have htrig_cls : qcls (.q_BODY_15_0_p00 : QState) false = 2 := by decide
  have hlt_cls : t.2.2.length < (triggerSuffix ds).length → qcls t.1 t.2.1 = 1 ∧
      qgeoOf t.1 t.2.1 = if t.2.1 then 6 else 5 := by
    intro h
    obtain ⟨hp, hb⟩ := hLt h
    obtain ⟨h1, -, h3⟩ := qtail_fact t.1 t.2.1 hp hb
    exact ⟨h1, h3⟩
  refine ⟨hlt7, ?_, ?_, ?_⟩
  · intro hg
    have h0 := h03 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h0; exact absurd h0 (by decide)
    · rw [hEq h] at h0; rw [htrig_cls] at h0; exact absurd h0 (by decide)
    · exact h
  · intro hg
    have h2 := h4 hg
    rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
    · rw [(hlt_cls h).1] at h2; exact absurd h2 (by decide)
    · exact h
    · rw [hGt h] at h2; exact absurd h2 (by decide)
  · intro hg
    have h1 := h56 hg
    have hlt : t.2.2.length < (triggerSuffix ds).length := by
      rcases lt_trichotomy t.2.2.length (triggerSuffix ds).length with h | h | h
      · exact h
      · rw [hEq h] at h1; rw [htrig_cls] at h1; exact absurd h1 (by decide)
      · rw [hGt h] at h1; exact absurd h1 (by decide)
    refine ⟨hlt, ?_, ?_⟩
    · have hg' := (hlt_cls hlt).2
      cases hb : t.2.1 <;> simp [hb] at hg' ⊢ <;> omega
    · have hsw := stations_suffix q6serDriver _ _ t ht
      exact List.suffix_of_suffix_length_le hsw
        (triggerSuffix_suffix d0 d1 mark c fs body ds)
        (by simp only [List.length_cons]; omega)

end Delivered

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

end Coverage

theorem posCell_pos (x y z : ℤ) : posCell (pos x y z) = (x, y, z) := rfl

/-- **A Boolean property of every cell of a Q6SER geometry**, from the links of the station
paths (reader, store, double, return, LO, marker, guide, fork) and, for the trigger geometry `4`,
BACKWRITE. -/
theorem all_qgCells (Q : Cell → Bool) (g : Fin 7)
    (hr : ∀ b : Bool, ((readerCells b).map posCell).all Q = true)
    (hs : ∀ b w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell).all
        Q = true)
    (hd : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map posCell).all
        Q = true)
    (hret : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map
        posCell).all Q = true)
    (hlo : ∀ w : Bool, Q (posCell (loCell w)) = true)
    (hm : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all Q = true)
    (hg : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all Q = true)
    (hf : Q (posCell (pos 31 1 0)) = true)
    (hbw : (g : ℕ) = 4 → (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
        Q = true) :
    (qgCells g).all Q = true := by
  refine Tile.Construction.Prefix.StationGeometryCells.qgeom_cases
      (fun L => (L.map posCell).all Q = true) g
    (fun b w tail trigger htg => ?_)
  simp only [List.all_map]
  have conv : ∀ L : List (Position 3), (L.map posCell).all Q = true → L.all (Q ∘ posCell) = true :=
    fun L h => by rwa [List.all_map] at h
  exact Tile.Construction.Prefix.StationGeometryCells.positions_all _ b w tail trigger
      (conv _ (hr b)) (conv _ (hs b w))
    (fun _ => conv _ (hd w)) (conv _ (hret w)) (hlo w) (fun _ => conv _ hm)
    (fun ht => conv _ (hbw (htg ht))) (conv _ hg) hf

theorem sepX_eq_all_sepCell (bad : ℤ → Bool) (L M : List Cell) :
    sepX bad L M = L.all (sepCell bad M) :=
  rfl

end

end Tile.Construction.Prefix.ReaderChainMaterial



end

-- source: Tile.Construction.Prefix.ReaderChainVacancyData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowTransport (mem_offset_stations_iff)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity tail_length_of_coupling rowDriver_origin)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells cellPos_posCell)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell row_translate_cp row_final_position)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells probe_y_bounds reset_y_bounds)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

/-- Every Q6SER geometry misses every row-zero PROBE geometry outside
`qProbeAllow`. -/
theorem q_probe_checked (g : Fin 7) (pg : Fin 4) :
    sepX (fun d => !qProbeAllow g pg d) (qgCells g) ((pgCells pg).map (frameCell 0)) = true := by
  apply sepX_of_filter
  revert g pg
  decide +kernel

/-- A weaker set of bad offsets keeps a cell check. -/
theorem sepCell_mono {bad bad' : ℤ → Bool} (hb : ∀ d, bad d = true → bad' d = true)
    {M : List Cell} {p : Cell} (h : sepCell bad' M p = true) : sepCell bad M p = true := by
  unfold sepCell at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have h2 := h q hq
  cases hbq : bad ((p.1 - q.1) / 32)
  · simp only [Bool.and_false, Bool.not_false]
  · rw [hb _ hbq] at h2
    exact h2

theorem all_sepCell_mono {bad bad' : ℤ → Bool} (hb : ∀ d, bad d = true → bad' d = true)
    {M L : List Cell} (h : L.all (sepCell bad' M) = true) : L.all (sepCell bad M) = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun p hp => sepCell_mono hb (h p hp)

theorem final_reader : ∀ b : Bool, ((readerCells b).map posCell).all finalFree = true := by
  decide +kernel

theorem final_store : ∀ b w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell).all finalFree =
        true := by
  decide +kernel

theorem final_double : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map posCell).all finalFree =
        true := by
  decide +kernel

theorem final_returning : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell).all finalFree =
        true := by
  intro w
  cases w <;> decide

theorem final_lo : ∀ w : Bool, finalFree (posCell (loCell w)) = true := by
  decide +kernel

theorem final_marker : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all
    finalFree = true := by
  decide +kernel

theorem final_guide : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all
    finalFree = true := by
  decide +kernel

theorem final_fork : finalFree (posCell (pos 31 1 0)) = true := by
  decide

/-- BACKWRITE meets the handoff column only four columns west: its cells at the handoff's
height and depth with column residue `31` lie in `-98 ≤ x ≤ 8` and are none of
`Tile.Construction.Prefix.Backwrite.offCells`, so they are at `x = -97`. -/
theorem final_backwrite :
    (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
      (sepCell (fun d => !decide (d = -4)) [frameCell 0 (31, 2, 0)]) = true := by
  have hfc : frameCell 0 (31, 2, 0) = (31, 19, -14) := by decide
  rw [List.all_map, List.all_eq_true, hfc]
  intro q hq
  obtain ⟨p, hp, he⟩ := Tile.Construction.Prefix.StationGeometryCells.mem_backwrite hq
  subst he
  have hx := Tile.Construction.Prefix.PathGeometry.backwrite_x_le p hp
  have hx' := Tile.Construction.Prefix.PathGeometry.backwrite_x_ge p hp
  have h1 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-65, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  have h2 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-33, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  have h3 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-1, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  obtain ⟨x, y, z⟩ := p
  change x ≤ 8 at hx
  change -98 ≤ x at hx'
  rw [Function.comp_apply, posCell_pos]
  simp only [sepCell, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hy : y = 19
  · by_cases hz : z = -14
    · by_cases hm : (x - 31) % 32 = 0
      · have n1 : x ≠ -65 := fun e => h1 (by rw [e, hy, hz])
        have n2 : x ≠ -33 := fun e => h2 (by rw [e, hy, hz])
        have n3 : x ≠ -1 := fun e => h3 (by rw [e, hy, hz])
        have hx97 : x = -97 := by omega
        subst hx97 hy hz
        decide
      · simp [hm]
    · simp [hz]
  · simp [hy]

/-- Offsets away from the trigger's are among all offsets. -/
theorem final_offsets_mono (g : Fin 7) (d : ℤ) (_ : (!decide (g.val = 4 ∧ d = -4)) = true) :
    (fun _ : ℤ => true) d = true :=
  Eq.refl true

/-- The row-zero PROBE handoff is touched only by the trigger, four columns west. -/
theorem q_final_checked (g : Fin 7) :
    sepX (fun d => !decide (g.val = 4 ∧ d = -4)) (qgCells g) [frameCell 0 (31, 2, 0)] = true := by
  have hb := final_offsets_mono g
  rw [sepX_eq_all_sepCell]
  exact all_qgCells _ g (fun b => all_sepCell_mono hb (final_reader b))
    (fun b w => all_sepCell_mono hb (final_store b w))
    (fun w => all_sepCell_mono hb (final_double w))
    (fun w => all_sepCell_mono hb (final_returning w)) (fun w => sepCell_mono hb (final_lo w))
    (all_sepCell_mono hb final_marker) (all_sepCell_mono hb final_guide)
    (sepCell_mono hb final_fork)
    (fun h4 => all_sepCell_mono (fun d hd => by simpa [h4] using hd) final_backwrite)

/-- Every Q6SER geometry misses every row-zero reset class outside `qResetAllow`. -/
theorem q_reset_checked (g : Fin 7) (cls : Fin 5) :
    sepX (fun d => !qResetAllow g cls d) (qgCells g)
      ((resetClassCells .even cls).map (frameCell 0)) = true := by
  apply sepX_of_filter
  revert g cls
  decide +kernel

theorem y_reader : ∀ b : Bool, ((readerCells b).map posCell).all yLow = true := by
  decide +kernel

theorem y_store : ∀ b w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_double : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_returning : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell).all yLow = true := by
  intro w
  cases w <;> decide

theorem y_lo : ∀ w : Bool, yLow (posCell (loCell w)) = true := by
  decide +kernel

theorem y_marker : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_guide : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_fork : yLow (posCell (pos 31 1 0)) = true := by
  decide

/-- Every BACKWRITE cell is at height at most 25 (`backwrite_y_le`). -/
theorem y_backwrite : (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
    yLow = true := by
  rw [List.all_map, List.all_eq_true]
  intro q hq
  obtain ⟨p, hp, he⟩ := Tile.Construction.Prefix.StationGeometryCells.mem_backwrite hq
  subst he
  have hy := Tile.Construction.Prefix.PathGeometry.backwrite_y_le p hp
  simp only [Function.comp_apply, posCell_pos, decide_eq_true_eq]
  exact hy

/-- Every Q6SER cell is at most at height 25. -/
theorem q_y_checked (g : Fin 7) : (qgCells g).all (fun c => decide (c.2.1 ≤ 25)) = true :=
  all_qgCells yLow g y_reader y_store y_double y_returning y_lo y_marker y_guide y_fork
    (fun _ => y_backwrite)

end Tile.Construction.Prefix.ReaderChainVacancy



end

-- source: Tile.Construction.Prefix.ReaderChainVacancy
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowTransport (mem_offset_stations_iff)

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity tail_length_of_coupling rowDriver_origin)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells cellPos_posCell)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell row_translate_cp row_final_position)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells probe_y_bounds reset_y_bounds)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

theorem pgeoEvenB_all (s : PState) : ∀ b, pgeoEvenB s b = true := by
  cases s <;> intro b <;> cases b <;> decide

theorem pgeo_even (s : PState) (b : Bool) :
    pgeoOf .even s b < 4 ∧ (pgeoOf .even s b % 2 = 1 ↔ b = true) := by
  have h := pgeoEvenB_all s b
  simpa only [pgeoEvenB, Bool.and_eq_true, decide_eq_true_eq] using h

/-- A Q6SER cell is below every PROBE/reset cell of a later generation. -/
theorem q_cell_miss_later (g : Fin 7) (a b : ℤ) (c : Cell) (hc : c ∈ qgCells g)
    (r : ℕ) (hr : 1 ≤ r) (d : Cell) (hd : (-1 : ℤ) ≤ d.2.1) :
    cp a c ≠ cp b (frameCell r d) := by
  have hyc := List.all_eq_true.mp (q_y_checked g) c hc
  have hc' : c.2.1 ≤ 25 := by simpa using hyc
  intro heq
  have hy := congrArg (fun q : Position 3 => q 1) heq
  simp only [cp, cellPos_one, addCell, col, frameCell, zero_add] at hy
  omega

/-- A placed row move is a cell of the station's own PROBE geometry. -/
theorem row_placed_geometry' (C M : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (j : ℕ) (move : PhysicalMove 3 Label)
    (hm : move ∈ (rowDriver C M ds k).placed s b j) :
    ∃ c ∈ pgCells (pgeoOf (rowParity k) s b),
      move.1 = Position.translate (rowOffset C M ds k) (cp (-(j : ℤ)) c) := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  refine ⟨posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf (rowParity k) s b) := by
      rw [← Tile.Construction.Probe.RowChain.geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate ((rowDriver C M ds k).origin j)
        (Position.translate (rowOffset C M ds k) q.1) = _
    rw [rowDriver_origin, Position.translate_commute]
    congr 1
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp _ _ _

/-- Every reset-required vacancy is a translated class cell, with its column
offset in `[-r, 0]` (the tail exactly at `0`). -/
theorem reset_need_geometry' (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ cls : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p cls,
      ((cls : ℕ) = 0 → a = 0) ∧ -(r : ℤ) ≤ a ∧ a ≤ 0 ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨out, hout, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hout
    simp only [resetSchedule, List.mem_append] at hpl
    rcases hpl with (htail | hcol) | hhead
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl htail
      refine ⟨0, 0, Entry.cell e, ?_, (by intro _; rfl), by omega, le_rfl, ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hcol
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), by omega, by omega, ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), by omega, by omega, ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
    · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hhead
      refine ⟨3, -(r : ℤ), Entry.cell e, ?_, (by norm_num), le_rfl, by omega, ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
  · have heq := Finset.mem_singleton.mp hq
    refine ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _, (by norm_num),
      le_rfl, by omega, ?_⟩
    exact heq

section Vacancy

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

/-- **Gate 3.** For every delivered word, the actual Q6SER schedule in the
chain frame writes no cell of `initialVacNeed`: neither the CHAIN route and
exit, nor any PROBE row or reset vacancy of the finite future reserve. -/
theorem delivered_misses_initialVacNeed_proof (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Disjoint (qCells S C (deliveredWord d0 d1 mark c fs body ds))
      (initialVacNeed S C M ds) := by
  have hts : (triggerSuffix ds).length + 2 = M :=
      Tile.Construction.Prefix.ReaderRetFrame.triggerSuffix_length_add_two M ds hlen
  have hts15 : (triggerSuffix ds).length = 15 + 6 * ds.length := triggerSuffix_length ds
  have hr0 : (Tile.Construction.Probe.RowFrame.probeTail ds 0).length = M + 1 :=
    tail_length_of_coupling M ds hlen 0
  rw [Finset.disjoint_left]
  intro p hpQ hpV
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp (List.mem_toFinset.mp hpQ)
  obtain ⟨t, ht, u, hu, hpu⟩ := qSchedule_geometry hpl
  obtain ⟨hg7, hg03, hg4, hg56⟩ :=
    station_geometry_region d0 d1 mark c fs body ds hfs t ht
  have hjC : t.2.2.length < C + 2 := by
    have := q6serDriver.stations_length_lt _ _ t ht
    rw [hC] at this
    exact this
  -- the written cell, in column form
  have hp : p = cp ((C : ℤ) + 1 - t.2.2.length) u := hpos.symm.trans hpu
  simp only [initialVacNeed, Finset.mem_union] at hpV
  rcases hpV with hch | hres
  · -- the CHAIN route and its exit
    have hmem : p ∈ (route (full C M)).map Prod.fst := by
      rw [route_full]
      exact List.mem_toFinset.mp hch
    obtain ⟨x, hx, hpx⟩ := mem_route hmem
    rw [pm_fst] at hpx
    obtain ⟨c', hc', hpc'⟩ := List.mem_map.mp hpx
    have hR := mem_full hx
    refine sepX_sound (q_chain_checked ⟨_, hg7⟩ x.1) hu hc' ?_ (hp.symm.trans hpc'.symm)
    obtain ⟨k, a⟩ := x
    cases k <;> simp only [R] at hR <;>
      simp only [qChainAllow, Bool.not_eq_true', decide_eq_false_iff_not] <;> omega
  · simp only [initialVacantReserve, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range] at hres
    rcases hres with ⟨k, -, hkv⟩ | ⟨k, -, hkv⟩
    · -- PROBE row `k`
      rcases Finset.mem_union.mp hkv with h | h
      · obtain ⟨t', ht', hpos'⟩ := mem_listUnion.mp h
        obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos')
        obtain ⟨c', hc', hcoord⟩ :=
          row_placed_geometry' C M ds k t'.1 t'.2.1 t'.2.2.length move hmove
        rw [row_translate_cp C M ds hlen] at hcoord
        have hpq : cp ((C : ℤ) + 1 - t.2.2.length) u =
            cp ((C : ℤ) + 1 + -(t'.2.2.length : ℤ)) (frameCell k c') :=
          hp.symm.trans (heq.symm.trans hcoord)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · -- row zero: bit-correlated certificate
          have ht0 : t' ∈ (Tile.Construction.Probe.Probe.probeDriver .even).stations pInitial
              (true :: Tile.Construction.Probe.RowFrame.probeTail ds 0) :=
            (mem_offset_stations_iff (Tile.Construction.Probe.Probe.probeDriver .even)
                (rowOffset C M ds 0)
              _ _ t').mp ht'
          obtain ⟨hpg4, hpgbit⟩ := pgeo_even t'.1 t'.2.1
          obtain ⟨hmax, hhead, hsep, htail⟩ := probe_station_bit M ds hlen t' ht0
          refine sepX_sound (q_probe_checked ⟨_, hg7⟩ ⟨_, hpg4⟩) hu
            (List.mem_map.mpr ⟨c', hc', rfl⟩) ?_ hpq
          simp only [qProbeAllow, Bool.not_eq_true', decide_eq_false_iff_not]
          rintro (⟨hg, hpg, hd⟩ | ⟨hg, hpg, hd1, hd2⟩ | ⟨hg, hpg, hd⟩ | ⟨hg, hpg, hd⟩)
          · have hj := hg4 hg
            have hb := hhead (by omega)
            have := hpgbit.mpr hb
            omega
          · have hj := hg4 hg
            have hb := hsep (by omega) (by omega)
            have := hpgbit.mp hpg
            rw [hb] at this
            exact absurd this (by decide)
          · obtain ⟨hj, hbit, hsq⟩ := hg56 (by omega)
            have hl : t.2.2.length = t'.2.2.length := by omega
            have heqs := suffix_eq_of_length hsq (htail (by omega)) (by simp [hl])
            have hbb : t.2.1 = t'.2.1 := (List.cons.inj heqs).1
            have h1 := hpgbit.mp hpg
            rw [← hbb] at h1
            have := hbit.mp h1
            omega
          · obtain ⟨hj, hbit, hsq⟩ := hg56 (by omega)
            have hl : t.2.2.length = t'.2.2.length := by omega
            have heqs := suffix_eq_of_length hsq (htail (by omega)) (by simp [hl])
            have hbb : t.2.1 = t'.2.1 := (List.cons.inj heqs).1
            have h1 := hbit.mpr hg
            rw [hbb] at h1
            have := hpgbit.mpr h1
            omega
        · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk c'
            (probe_y_bounds ⟨_, Tile.Construction.Probe.GuideProducer.pgeoOf_lt _ _ _⟩ c' hc').1 hpq
      · -- the row's handoff
        have heq := Finset.mem_singleton.mp h
        rw [row_final_position] at heq
        have hf : Position.translate (rowOffset C M ds k) (pos 31 2 0) =
            cp ((C : ℤ) + 1) (frameCell k (31, 2, 0)) := by
          simpa only [cp_zero, cellPos, add_zero] using row_translate_cp C M ds hlen k 0 (31, 2, 0)
        have hpq := hp.symm.trans (heq.trans hf)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · refine sepX_sound (q_final_checked ⟨_, hg7⟩) hu (List.mem_singleton_self _) ?_ hpq
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk (31, 2, 0) (by norm_num) hpq
    · -- reset `k`
      obtain ⟨cls, a', c', hc', -, hlo, hhi, heq⟩ := reset_need_geometry' S _ _ _ _ hkv
      rw [row_translate_cp C M ds hlen] at heq
      have hpq := hp.symm.trans heq
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hr0] at hlo
        refine sepX_sound (q_reset_checked ⟨_, hg7⟩ cls) hu (List.mem_map.mpr ⟨c', hc', rfl⟩)
          ?_ hpq
        simp only [qResetAllow, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨hg, -, hd⟩
        have hj := hg4 hg
        omega
      · exact q_cell_miss_later ⟨_, hg7⟩ _ _ u hu k hk c' (reset_y_bounds _ cls c' hc').1 hpq

end Vacancy

end Tile.Construction.Prefix.ReaderChainVacancy



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.ReaderChainVacancy in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Passes.Declared in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Prefix.PrefixReader (q6serDriver) in
open Tile.Construction.Chain.Chain in
open Tile.Construction.Probe.Reset in
open Tile.Construction.Prefix.ReaderTriggerWord in
open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity) in
open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt) in
open Tile.Construction.Probe.Word (probeWord rowWord val) in
open Tile.Construction.Probe.RowReset (posCell pgCells) in
open Tile.Construction.Probe.LedgerChainSeparation (frameCell) in
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells) in
open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve) in
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial in
open Tile.Construction.Prefix.ReaderChainMaterial in
theorem solution :
    ∀ (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool)) (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool) (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2),
    Disjoint (qCells S C (deliveredWord d0 d1 mark c fs body ds))
      (initialVacNeed S C M ds) :=
  @Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed_proof
end
