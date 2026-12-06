-- Prove2me | solution 1 for Tile.Construction.Chain.Templates.kindCells_box
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:53:48.886725+00:00
-- url     : https://prove2.me/submissions/39f2b5f0-0b4f-43a9-8c1b-482cf7db3074

import Definitions.hex_f9.hex_13.Def_Tile_Construction_Chain_Templates
import Definitions.hex_f4.hex_61.Def_Tile_Construction_Chain_TdmBox
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Init.Data.List.Lemmas
import Mathlib.Data.List.Chain
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]

theorem outsBefore_le_last (w : List Bool) (g : ℕ) (hg : g ≤ phasePass (w.length - 1)) :
    outsBefore g ≤ w.length - 1 := by
  unfold phasePass outsBefore at *; omega

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Chain.TdmBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdmBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Geometry.Segments (InReg region_of_covers)

theorem stationPart_eq_run (p : Bool) (u : Position 3) :
    ∀ (v : List Bool), stationPart p v u = stationRunCells p u v
  | [] => rfl
  | b :: w => by
      simp only [stationPart, sufStations, List.flatMap_cons, stationRunCells]
      congr 1
      exact stationPart_eq_run p u w

theorem segRun_false_eq (p : Bool) (u : Position 3) (n : ℕ) :
    ∀ (v : List Bool), v.length ≤ n →
      segRunCells p u n false v =
        (sufStations v).flatMap fun t =>
          (segCells p (decide (t.2 = n))).map fun c => cAt u (slot c (n - t.2))
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [segRunCells, sufStations, List.flatMap_cons, hd]
      rw [segRun_false_eq p u n w (by omega)]

theorem segPart_eq_run (p b : Bool) (w : List Bool) (u : Position 3) :
    segPart p w (b :: w) u = segRunCells p u w.length true (b :: w) := by
  simp only [segPart, sufStations, List.flatMap_cons, segRunCells, decide_true]
  rw [segRun_false_eq p u w.length w le_rfl]

/-- **The TDM position schedule is the `TDN` position schedule** `fullCells`
(`Tile.Construction.Passes.Tdn.KCells`), placement for placement. -/
theorem tdmSched_eq_fullCells (p b : Bool) (w : List Bool) (u : Position 3) :
    tdmSched p b w u = fullCells p b w u := by
  simp only [tdmSched, fullCells, prefixPart, headPart, stationPart_eq_run, segPart_eq_run]

end Tile.Construction.Chain.TdmBox



end

-- source: Tile.Construction.Travel.Cells
section

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Travel.Travel

end Tile.Construction.Travel.Travel

namespace Tile.Construction.Travel.ChainTravelBox

end Tile.Construction.Travel.ChainTravelBox

namespace Tile.Construction.Travel.Cells

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos cellPos_zero cellPos_one cellPos_two)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Construction.Travel.Travel (Parity bnat)

open Tile.Geometry.Segments (polyline pieceBoxes covers_polyline InReg region_of_covers)

/-- **The station box**: every cell lies in `[-1, 31] × [-1, 20] × [0, 7]`, read off the
corners. -/
theorem stationCells_box (p b w : Bool) :
    ∀ c ∈ stationCells p b w,
      -1 ≤ c.1 ∧ c.1 ≤ 31 ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 20 ∧ 0 ≤ c.2.2 ∧ c.2.2 ≤ 7 := by
  intro c hc
  have h := region_of_covers (covers_polyline (Rule.flatStationTurns p b w))
    (x0 := -1) (x1 := 31) (y0 := -1) (y1 := 20) (z0 := 0) (z1 := 7)
    (by cases p <;> cases b <;> cases w <;> decide +kernel) c hc
  unfold InReg at h
  exact h

/-- **Every cell of the pass lies in the tight box of its leg frame**:
`[-1, 32L - 1] × [-1, 20] × [0, 7]`, `L = |w|`. -/
theorem runCells_tight (p : Bool) :
    ∀ (s : Fin nStates) (w : List Bool), ∀ q ∈ runCells p s w,
      Tile.Construction.Travel.ChainTravelBox.TightBox w.length
          (Tile.Construction.Travel.ChainTravelBox.legLocal w.length q)
  | _, [] => by simp [runCells]
  | s, b :: w => by
    intro q hq
    simp only [runCells, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨c, hc, rfl⟩ | hq
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stationCells_box p b (written s b) c hc
      simp only [Tile.Construction.Travel.ChainTravelBox.TightBox,
          Tile.Construction.Travel.ChainTravelBox.legLocal, stationAt, cellPos_zero,
        cellPos_one, cellPos_two, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · have h := runCells_tight p (step s b) w q hq
      simp only [Tile.Construction.Travel.ChainTravelBox.TightBox,
          Tile.Construction.Travel.ChainTravelBox.legLocal, List.length_cons,
        Nat.cast_add, Nat.cast_one] at h ⊢
      omega

/-- **Every cell of a pass of `Lz n` symbols lies in `stdBox n`** of its leg frame. -/
theorem runCells_stdBox (n : ℕ) (p : Bool) (s : Fin nStates) (w : List Bool)
    (hL : (w.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n) (q : Position 3)
        (hq : q ∈ runCells p s w) :
    Tile.Construction.Chain.Footprint.stdBox n (Tile.Construction.Travel.ChainTravelBox.legLocal
        w.length q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runCells_tight p s w q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  omega

end Tile.Construction.Travel.Cells



end

-- source: Tile.Construction.Chain.TdnBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdnBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero fullCells)

/-- **Every position of a `TDN` pass lies in the R1 pass box** of its leg frame
(`fullCells`, row-free): it is the TDM schedule (`tdmSched_eq_fullCells`), whose
exact box `Tile.Construction.Chain.TdmBox.tdm_pass_box` has `z ≤ 11`. -/
theorem tdnk_fullCells_box (p b : Bool) (w : List Bool) (u : Position 3) :
    ∀ q ∈ fullCells p b w u, InBox w (legLocal w u q) := by
  intro q hq
  rw [← Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells] at hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Tile.Construction.Chain.TdmBox.tdm_pass_box p b w u q hq
  have e : legLocal w u q = Tile.Construction.Chain.TdmBox.tdmLocal w u q := rfl
  rw [e]
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-- **A `TDN` pass of the R5 word length lies in `Tile.Construction.Chain.Footprint.stdBox`** in its
leg frame (`fullCells`, row-free). -/
theorem tdnk_fullCells_stdBox (n : ℕ) (p b : Bool) (w : List Bool) (u : Position 3)
    (hn : (w.length : ℤ) + 1 = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ q ∈ fullCells p b w u, Tile.Construction.Chain.Footprint.stdBox n (legLocal w u q) := by
  intro q hq
  have h := tdnk_fullCells_box p b w u q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hn]
  exact h

end Tile.Construction.Chain.TdnBox



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

theorem translate_ofs_apply (a b : ℤ) (q : Position 3) :
    Position.translate (ofs a b) q 0 = q 0 + a ∧ Position.translate (ofs a b) q 1 = q 1 + b ∧
      Position.translate (ofs a b) q 2 = q 2 := by
  simp [Position.translate_apply, pos]
  constructor <;> ring

section Keys

variable {w : List Bool}

open Tile.Construction.Passes.Delay.Word Tile.Construction.Passes.Delay.Transducer in
/-- **The key of pass `g`** (`g ≤ p_{L-1}`): idle at an idle phase, or the
deposit of output `m` at `g = p_m`. -/
theorem passKey_cases (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) :
    (isOutPhase (g % 32) = false ∧ passKey w g = .idle (g % 32)) ∨
    (∃ m < w.length, g = phasePass m ∧ isOutPhase (g % 32) = true ∧
      passKey w g = .deposit (g % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  by_cases hout : phasePass (outsBefore g) = g
  · right
    have hm := outsBefore_le_last w g hg
    refine ⟨outsBefore g, by omega, hout.symm, (output_iff g).1 hout, ?_⟩
    have := hdep (outsBefore g) (by omega)
    rw [hout] at this
    exact this
  · left
    refine ⟨?_, hidle g hg hout⟩
    cases h : isOutPhase (g % 32)
    · rfl
    · exact absurd ((output_iff g).2 h) hout

theorem passKey_live (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) : (passKey w g).live = true := by
  rcases passKey_cases hw hL g hg with ⟨hph,hk⟩ | ⟨m,hm,hgm,hph,hk⟩ <;>
    simp [hk,DKey.live]

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Apart

end Tile.Construction.Passes.Delay.Stage



end

-- source: Tile.Construction.Chain.DelayBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.Stage

open Tile.Construction.Passes.Delay.Word (passKey)

theorem tr0 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 0 = q 0 + a :=
  (translate_ofs_apply a b q).1

theorem tr1 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 1 = q 1 + b :=
  (translate_ofs_apply a b q).2.1

theorem tr2 (a b : ℤ) (q : Position 3) : Position.translate (ofs a b) q 2 = q 2 :=
  (translate_ofs_apply a b q).2.2

theorem geom_ext (p : Parity) (b bp : Bool) : ∀ q ∈ geom p b bp,
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  have h : (geom p b bp).all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7)) = true := by
    cases p <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem segF_ext : ∀ q ∈ segGeomF,
    -1 ≤ q 0 ∧ q 0 ≤ 32 ∧ 8 ≤ q 1 ∧ q 1 ≤ 18 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9 := by
  have h : segGeomF.all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 32 ∧ 8 ≤ q 1 ∧ q 1 ≤ 18 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem segM_ext : ∀ q ∈ segGeomM,
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ 8 ≤ q 1 ∧ q 1 ≤ 19 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9 := by
  have h : segGeomM.all (fun q =>
      decide (-1 ≤ q 0 ∧ q 0 ≤ 31 ∧ 8 ≤ q 1 ∧ q 1 ≤ 19 ∧ -1 ≤ q 2 ∧ q 2 ≤ 9)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem head_ext : ∀ q ∈ headGeom,
    -3 ≤ q 0 ∧ q 0 ≤ 1 ∧ 8 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  have h : headGeom.all (fun q =>
      decide (-3 ≤ q 0 ∧ q 0 ≤ 1 ∧ 8 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

/-- A live structural pass key belongs to the finite source-key image. -/
theorem passKey_mem_liveKeys {w : List Bool} {g : ℕ}
    (h : (passKey w g).live = true) : passKey w g ∈ liveKeys := by
  rw [Tile.Construction.Passes.Delay.Control.liveKeys, Finset.mem_image]
  refine ⟨⟨passState w g, ?_⟩, Finset.mem_univ _, ?_⟩
  · exact h
  · rfl

/-- Prefix extents of the live keys; only a first-output key dips below `y = -1`. -/
theorem prefix_ext : ∀ k ∈ liveKeys, ∀ q ∈ prefixGeom k,
    31 ≤ q 0 ∧ q 0 ≤ 45 ∧ (if k.first then -15 else -1) ≤ q 1 ∧ q 1 ≤ 18 ∧
      -3 ≤ q 2 ∧ q 2 ≤ 5 := by
  have h : ∀ k ∈ liveKeys, (prefixGeom k).all (fun q =>
      decide (31 ≤ q 0 ∧ q 0 ≤ 45 ∧ (if k.first then -15 else -1) ≤ q 1 ∧ q 1 ≤ 18 ∧
        -3 ≤ q 2 ∧ q 2 ≤ 5)) = true := by
    decide +kernel
  intro k hk q hq
  exact of_decide_eq_true (List.all_eq_true.mp (h k hk) q hq)

/-- Gate-route extents of the live keys. -/
theorem z_ext : ∀ k ∈ liveKeys, ∀ q ∈ zGeom k,
    31 ≤ q 0 ∧ q 0 ≤ 51 ∧ -1 ≤ q 1 ∧ q 1 ≤ 21 ∧ -2 ≤ q 2 ∧ q 2 ≤ 4 := by
  have h : ∀ k ∈ liveKeys, (zGeom k).all (fun q =>
      decide (31 ≤ q 0 ∧ q 0 ≤ 51 ∧ -1 ≤ q 1 ∧ q 1 ≤ 21 ∧ -2 ≤ q 2 ∧ q 2 ≤ 4)) = true := by
    decide +kernel
  intro k hk q hq
  exact of_decide_eq_true (List.all_eq_true.mp (h k hk) q hq)

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

theorem stCell_local (h : StCell p0 w g c) :
    -1 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) - 1 ∧
    -1 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 20 ∧
    0 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 7 := by
  obtain ⟨k, hk, q, hq, rfl⟩ := h
  have := geom_ext _ _ _ q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

theorem segCell_local (h : SegCell w g c) :
    -1 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) ∧
    8 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 19 ∧
    -1 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 9 := by
  obtain ⟨i, hi, q, hq, rfl⟩ := h
  simp only [dlyLocal, tr0, tr1, tr2]
  split_ifs at hq with h0
  · have := segF_ext q hq
    omega
  · have := segM_ext q hq
    omega

theorem headCell_local (hL : 1 ≤ w.length) (h : HeadCell w g c) :
    -3 ≤ (dlyLocal w.length g c).1 ∧ (dlyLocal w.length g c).1 ≤ 1 ∧
    8 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 25 ∧
    -1 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 11 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := head_ext q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

theorem preCell_local (hk : passKey w g ∈ liveKeys) (h : PreCell w g c) :
    32 * (w.length : ℤ) - 1 ≤ (dlyLocal w.length g c).1 ∧
    (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) + 13 ∧
    (if (passKey w g).first then -15 else -1) ≤ (dlyLocal w.length g c).2.1 ∧
    (dlyLocal w.length g c).2.1 ≤ 18 ∧
    -3 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 5 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := prefix_ext _ hk q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  generalize (if (passKey w g).first then (-15 : ℤ) else -1) = t at *
  omega

theorem zCell_local (hk : passKey w g ∈ liveKeys) (h : ZCell w g c) :
    32 * (w.length : ℤ) - 1 ≤ (dlyLocal w.length g c).1 ∧
    (dlyLocal w.length g c).1 ≤ 32 * (w.length : ℤ) + 19 ∧
    -1 ≤ (dlyLocal w.length g c).2.1 ∧ (dlyLocal w.length g c).2.1 ≤ 21 ∧
    -2 ≤ (dlyLocal w.length g c).2.2 ∧ (dlyLocal w.length g c).2.2 ≤ 4 := by
  obtain ⟨q, hq, rfl⟩ := h
  have := z_ext _ hk q hq
  simp only [dlyLocal, tr0, tr1, tr2]
  omega

end Pieces

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

/-- **The exact box.**  Every cell of every round `g ≤ p_{L-1}` of a DELAY stage lies,
in the leg frame, in `x ∈ [-3, 32L + 19]`, `y ∈ [-15, 25]`, `z ∈ [-3, 11]`. -/
theorem roundCell_exact (hg : g ≤ lastPass w) (h : RoundCell p0 w g c) :
    ExactBox w.length (dlyLocal w.length g c) := by
  unfold ExactBox
  rcases h with h | ⟨-, h | h | h⟩ | ⟨-, h⟩
  · have := stCell_local h; omega
  · have := preCell_local (passKey_mem_liveKeys (passKey_live hw hL g hg)) h
    have hif : (-15 : ℤ) ≤ (if (passKey w g).first then -15 else -1) := by split <;> norm_num
    omega
  · have := segCell_local h; omega
  · have := headCell_local (by omega) h; omega
  · have := zCell_local (passKey_mem_liveKeys (passKey_live hw hL g hg)) h; omega

end Rounds

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
/-- The exact DELAY box lies in the footprint's `dlyBox`. -/
theorem exactBox_dlyBox (n : ℕ) (u : Tile.Construction.Model.Scale.Pt)
    (h : ExactBox (Tile.Construction.Chain.RetentionHome.Lz n) u) :
    Tile.Construction.Chain.Footprint.dlyBox n u := by
  unfold ExactBox at h
  unfold Tile.Construction.Chain.Footprint.dlyBox
  omega

end Sched

end Tile.Construction.Chain.DelayBox



end

-- source: Tile.Construction.Chain.Templates
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Templates

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Lz Leg vec)

open Tile.Construction.Model.Scale (Pt rot rot1)

section Frames

variable (n : ℕ) (b : Position 3) (s : ℕ) (l : ChainLeg)

end Frames

theorem tdnCells_box (n : ℕ) : ∀ v ∈ tdnCells n, stdBox n v := by
  rintro v ⟨p, bb, w, u, hw, q, hq, rfl⟩
  exact Tile.Construction.Chain.TdnBox.tdnk_fullCells_stdBox n p bb w u hw q hq

theorem travelCells_box (n : ℕ) : ∀ v ∈ travelCells n, stdBox n v := by
  rintro v ⟨p, st, w, hw, q, hq, rfl⟩
  exact Tile.Construction.Travel.Cells.runCells_stdBox n p st w hw q hq

theorem delayCells_box (n : ℕ) (i : ℤ) : ∀ v ∈ delayCells n i, dlyBox n v := by
  rintro v ⟨p0, w, g, hw, hL, hn, -, hg, c, hc, rfl⟩
  have h := Tile.Construction.Chain.DelayBox.roundCell_exact hw hL hg hc
  rw [hn] at h
  exact Tile.Construction.Chain.DelayBox.exactBox_dlyBox n _ h

variable {n : ℕ}

theorem kindCells_box_proof (G : GenBoxes n) :
    ∀ k i u, u ∈ kindCells n G k i → kindBox n k.template u := by
  intro k i u h
  cases k with
  | out => exact G.out_box i u h
  | lift => exact G.lift_box i u h
  | tdm => exact G.tdm_box i u h
  | tdn => exact tdnCells_box n u h
  | delay => exact delayCells_box n i u h
  | travel =>
    rcases h with h | h
    · exact travelCells_box n u h
    · exact G.trvRoute_box i u h

end Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Templates in
#print axioms tdnCells_box

open Tile.Construction.Chain.Templates in
#print axioms travelCells_box

open Tile.Construction.Chain.Templates in
#print axioms delayCells_box

open Tile.Construction.Chain.Templates in
#print axioms roles_template



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Chain in
open Tile.Construction.Chain.Templates in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Chain.Footprint in
open Tile.Construction.Chain.RetentionHome (Lz Leg vec) in
open Tile.Construction.Model.Scale (Pt rot rot1) in
theorem solution :
    ∀ {n : ℕ} (G : GenBoxes n),
    ∀ k i u, u ∈ kindCells n G k i → kindBox n k.template u :=
  @Tile.Construction.Chain.Templates.kindCells_box_proof
end
